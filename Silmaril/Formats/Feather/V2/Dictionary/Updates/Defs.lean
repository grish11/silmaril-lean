module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! Independent dictionary metadata for the uncompressed little-endian V5
profile. The caller supplies the singleton field. Only the dictionary vector
and the visited message headers are needed here. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Updates

open Arrow (RecordBatch FileBlock)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.File.Delta (OpenError DictionaryError)
open Arrow.Dictionary.File.Delta.Internal (Budget)
open V1 (FBTable)
open V1.FlatBuffers
open Temporal.Metadata (VectorAt EmptyVector LongAt BlockAt)

/-- RecordBatch at the original nested table address, with no fabricated
tag-3 envelope. Descriptor order and zero lengths are significant. -/
structure DataAt (ipc : Arrow.Limits) (s : KBytes) (t : FBTable) (r : RecordBatch) where
  layout : TableAt s t
  shape : t.slots ≤ 5
  rows : ScalarField s t 0 8 r.rowCount
  signed : r.rowCount < 2^63
  rowLimit : r.rowCount ≤ ipc.rows
  nodeStart : Nat
  bufferStart : Nat
  nodeVector : VectorAt s t 1 16 8 nodeStart r.nodes.length
  bufferVector : VectorAt s t 2 16 8 bufferStart r.buffers.length
  nodeLimit : r.nodes.length ≤ ipc.fields
  bufferLimit : r.buffers.length ≤ 3 * ipc.fields
  compression : FieldAbsent s t 3
  variadic : EmptyVector s t 4 8
  nodes : List.Forall₂ (fun i n =>
    LongAt s (nodeStart + 16 * i) n.length ∧ LongAt s (nodeStart + 16 * i + 8) n.nullCount)
    (List.range r.nodes.length) r.nodes
  buffers : List.Forall₂ (fun i b =>
    LongAt s (bufferStart + 16 * i) b.offset ∧ LongAt s (bufferStart + 16 * i + 8) b.length)
    (List.range r.buffers.length) r.buffers

/-- [DictionaryBatch](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L122-L161).
A missing scalar supplies zero, hence ID 0 or isDelta false. -/
structure DictionaryAt (ipc : Arrow.Limits) (s : KBytes) (m : BatchMessage) where
  msg : Temporal.Metadata.MessageAt ipc s 2 m.bodyLength
  shape : msg.payload.slots ≤ 3
  word : Nat
  delta : Bool
  idSlot : ScalarField s msg.payload 0 8 word
  flag : ScalarField s msg.payload 2 1 (if delta then 1 else 0)
  kind : m.kind = .dictionary (signedValue 8 word) delta
  data : FBTable
  link : RefField s msg.payload 1 (some data.start)
  record : DataAt ipc s data m.metadata

/-- Include ordinary records to express a wrong-role refusal. -/
inductive HeaderAt (ipc : Arrow.Limits) (s : KBytes) : BatchMessage → Prop where
  | dictionary {m} : DictionaryAt ipc s m → HeaderAt ipc s m
  | record {r len} : Temporal.Metadata.BatchAt ipc s r len → HeaderAt ipc s ⟨.record, r, len⟩

structure FrameAt (ipc : Arrow.Limits) (input : KBytes) (offset size : Nat) (m : BatchMessage) : Prop where
  envelope : Arrow.EnvelopeWire ipc input.toList offset (.metadata size)
  header : HeaderAt ipc (input.slice (offset + 8) size) m
  padded : m.bodyLength % 8 = 0

/-- [Footer.dictionaries](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50)
in the trailer-delimited footer. This does not establish schema agreement,
record coverage, body availability or EOS. -/
structure FooterVector (ipc : Arrow.Limits) (input : KBytes) (ds : List FileBlock) where
  span : Arrow.FileReader.FooterSpan input
  magic : input.read (input.len - 6) 6 = Arrow.FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signed : span.length < 2^31
  root : FBTable
  first : Nat
  header : Temporal.Metadata.RootAt ipc (input.slice span.start span.length) root
  vector : VectorAt (input.slice span.start span.length) root 2 24 8 first ds.length
  blocks : List.Forall₂ (fun i b => BlockAt (input.slice span.start span.length) (first + 24 * i) b)
    (List.range ds.length) ds

/-- Both lengths are padded. In the modern envelope the metadata extent
includes the eight-byte prefix. Check the role and ID before charging. -/
def step (ipc : Arrow.Limits) (field : Field) (delta : Bool) (ordinal : Nat)
    (d : FileBlock) (size : Nat) (m : BatchMessage) (b : Budget) : Except OpenError Budget :=
  let fail := fun e => Except.error (.dictionary ordinal d.offset e)
  if 8 + size ≠ d.metadataLength then fail (.descriptor (.malformed .metadataLength))
  else if m.bodyLength ≠ d.bodyLength then fail (.descriptor (.malformed .bodyLength))
  else match m.kind with
  | .record => fail (.message .missingDictionary)
  | .dictionary id flag =>
    if id ≠ field.id then fail (.message (.wrongId field.id id))
    else if flag ≠ delta then fail (if delta then .message .replacement else .deltaWithoutBase)
    else if m.bodyLength > ipc.bodyBytes then fail (.message (.body (.limit .bodyBytes)))
    else if m.bodyLength > b.bytes then fail .dictionaryBytesLimit
    else if m.metadata.rowCount > b.entries then fail (.message .entryLimit)
    else if b.size + m.metadata.rowCount > b.work then fail .dictionaryWorkLimit
    else .ok ⟨b.bytes - m.bodyLength, b.entries - m.metadata.rowCount,
      b.work - (b.size + m.metadata.rowCount), b.size + m.metadata.rowCount⟩

abbrev Entry := FileBlock × BatchMessage

def initial (limits : Arrow.Dictionary.File.Delta.Limits) : Budget :=
  ⟨limits.dictionaryBytes, limits.file.entries, limits.dictionaryWork, 0⟩

/-- Each visit charges the resulting dictionary size, even on an empty
append. This is the native work budget, with no peak allocation bound. -/
def work (size : Nat) : List Entry → Nat
  | [] => 0
  | (_, m) :: xs =>
    let next := size + m.metadata.rowCount
    next + work next xs

/-- A refused prefix ends at its first failing header. No evidence about
later messages or any dictionary body is needed. -/
inductive Replay (ipc : Arrow.Limits) (input : KBytes) (field : Field) :
    Bool → Nat → Budget → List FileBlock → Except OpenError (List Entry × Budget) → Prop where
  | done {i b} : Replay ipc input field true i b [] (.ok ([], b))
  | refused {delta i b d ds size m e} :
    FrameAt ipc input d.offset size m → step ipc field delta i d size m b = .error e →
    Replay ipc input field delta i b (d :: ds) (.error e)
  | more {delta i b d ds size m next result} :
    FrameAt ipc input d.offset size m → step ipc field delta i d size m b = .ok next →
    Replay ipc input field true (i + 1) next ds result →
    Replay ipc input field delta i b (d :: ds) (result.map fun (xs, rest) => ((d, m) :: xs, rest))

/-- All computational fields of an update. Its other fields are proofs. -/
def entry {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {field : Field} {delta : Bool}
    (u : Arrow.Dictionary.File.Delta.Update lim input field delta) : Entry :=
  (u.descriptor, u.block.message)

end Silmaril.Formats.Feather.V2.Dictionary.Updates
