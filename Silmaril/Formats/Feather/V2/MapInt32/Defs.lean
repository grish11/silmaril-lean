module

public import Silmaril.Formats.Feather.V2.MapInt32.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! [Map](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L118-L146)
uses List layout with one required Struct of key then value. The key is
required. This profile chooses nullable values. The names are unrestricted.
Hashability and uniqueness are application obligations. keysSorted is a
declaration. These physical witnesses do not certify key order. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.MapInt32

open Arrow hiding Field Row
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

structure BranchAt (s : KBytes) (offset tag : Nat) (optional : Bool) (arity : Nat) (name : String) where
  field : FBTable
  payload : FBTable
  label : Option String
  link : UOffset s offset field.start
  layout : TableAt s field
  shape : field.slots ≤ 7
  text : Metadata.TextAt s field 0 label
  nameEq : label.getD "" = name
  nullable : ScalarField s field 1 1 (if optional then 1 else 0)
  typeTag : ScalarField s field 2 1 tag
  typeRef : RefField s field 3 (some payload.start)
  typeLayout : TableAt s payload
  dictionary : FieldAbsent s field 4
  first : Nat
  children : Metadata.VectorAt s field 5 4 4 first arity
  custom : Metadata.EmptyVector s field 6 4

structure FieldAt (s : KBytes) (offset : Nat) (f : Field) where
  parent : BranchAt s offset 17 true 1 f.name
  shape : parent.payload.slots ≤ 1
  sorted : ScalarField s parent.payload 0 1 (if f.keysSorted then 1 else 0)
  entries : BranchAt s parent.first 13 false 2 f.entriesName
  empty : entries.payload.slots ≤ 0
  key : Metadata.FieldAt s entries.first ⟨f.keyName, false, .primitive .int32⟩
  value : Metadata.FieldAt s (entries.first + 4) ⟨f.valueName, true, .primitive .int32⟩

structure SchemaAt (limits : Limits) (s : KBytes) (t : FBTable) (f : Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first 1
  budget : 1 ≤ limits.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  field : FieldAt s first f

/-- Both omitted and explicitly false keysSorted normalize to false. -/
def SchemaBytes (limits : Limits) (s : KBytes) (f : Field) : Prop :=
  ∃ msg : Metadata.MessageAt limits s 1 0, Nonempty (SchemaAt limits s msg.payload f)

/-- [Preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L91-L100)
visits the map, entries, key and value. The struct has only a validity buffer. -/
def record (layout : Layout) : RecordBatch :=
  ⟨layout.parent.length, [layout.parent, layout.entries, layout.key, layout.value], layout.buffers⟩

/-- Original envelope, padded metadata and body extent. Payload and
running budgets are separate so that refusal can use the same frame. -/
structure FrameAt (limits : Stream.Limits) (input : KBytes) (offset size length : Nat)
    (layout : Layout) where
  source : input.wf = true
  envelope : EnvelopeWire limits.ipc input.toList offset (.metadata size)
  metadata : Metadata.BatchAt { limits.ipc with fields := min 4 limits.ipc.fields }
    (input.slice (offset + 8) size) (record layout) length
  aligned : (offset + 8 + size) % 8 = 0
  padded : length % 8 = 0
  bound : length ≤ limits.ipc.bodyBytes
  inside : offset + 8 + size + length ≤ input.len

/-- Entry and key are present. Each primitive CellWire requires a
little-endian word even for a value with a clear validity bit. -/
def EntryAt (bits : KBytes) (keys values : Body.ColumnBuffers) (i : Nat) (x : Entry) : Prop :=
  Body.validAt bits i = some true ∧
    Body.CellWire keys i (some (.int32 x.1)) ∧ Body.CellWire values i (x.2.map Value.int32)

/-- The two signed offsets bound the same ordered pair sequence for
every map, including a null parent with a nonempty hidden segment. -/
def Slot (bits offsets : KBytes) (xs : List Entry) (i : Nat) (row : Row) : Prop :=
  ∃ (valid : Bool) (lo hi : Nat), Body.validAt bits i = some valid ∧
    offsets.readLE (4 * i) 4 = some lo ∧ offsets.readLE (4 * (i + 1)) 4 = some hi ∧
    lo ≤ hi ∧ hi < 2^31 ∧ hi ≤ xs.length ∧
    row = if valid then some (xs.extract lo hi) else none

def RowsAt (l : Layout) (body : KBytes) (rows : List Row) : Prop :=
  l.Fits body ∧ rows.countP Option.isNone = l.parent.nullCount ∧
  ∃ xs : List Entry, xs.countP (fun x => x.2.isNone) = l.value.nullCount ∧
    List.Forall₂ (EntryAt (Body.sliceBuffer body l.entryBits) (l.keys body) (l.values body))
      (List.range l.entries.length) xs ∧
    List.Forall₂ (Slot (Body.sliceBuffer body l.parentBits) (Body.sliceBuffer body l.offsets) xs)
      (List.range l.parent.length) rows

end Silmaril.Formats.Feather.V2.MapInt32
