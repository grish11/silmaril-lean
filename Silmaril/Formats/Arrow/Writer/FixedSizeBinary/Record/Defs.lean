module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Defs

/-! One opt-in little-endian, uncompressed V5 FixedSizeBinary record.
The caller supplies the ordered declarations from the schema frame. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record

open MetadataWriter.FixedSizeBinarySchema (Declaration WidthOK)

structure Column where
  field : Declaration
  slots : List Slot
  deriving DecidableEq

def Column.node (c : Column) : FieldNode :=
  ⟨c.slots.length, c.slots.countP Option.isNone⟩

def Column.parts (c : Column) : List KBytes := pieces c.field.width c.slots

def Column.Shape (n : Nat) (c : Column) : Prop :=
  WidthOK c.field.width ∧ c.slots.length = n ∧ ∀ x ∈ c.slots, Fits c.field x

instance (n : Nat) (c : Column) : Decidable (c.Shape n) := by
  unfold Column.Shape
  infer_instance

def padded (n : Nat) : Nat := n + padding n

def metadataSize (fields : Nat) : Nat := MetadataWriter.Wire.batchSize fields (2 * fields)

def bodyExtent (n : Nat) (cs : List Column) : Nat :=
  (cs.map fun c => bodySize c.field.width n).sum

/-- Per-message bounds. This predicate does not count earlier or later records. -/
structure Bounds (l : Limits) (n fields size : Nat) : Prop where
  rows : n ≤ l.rows
  signedRows : n < 2^63
  count : fields ≤ l.fields
  metadata : metadataSize fields ≤ l.metadataBytes
  signedMetadata : metadataSize fields < 2^31
  body : size ≤ l.bodyBytes
  signedBody : size < 2^63

def message (n : Nat) (cs : List Column) (ds : List Buffer) (size : Nat) : Message :=
  ⟨.recordBatch ⟨n, cs.map Column.node, ds⟩, size⟩

/-- Independent bytes in the shared writer's metadata spelling. -/
def frame (n : Nat) (cs : List Column) (ds : List Buffer) (body : KBytes) : KBytes :=
  let metadata := MetadataWriter.encode (message n cs ds body.len)
  StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)

def pack (cs : List Column) := packBuffers 0 (cs.flatMap Column.parts)

def canonical (n : Nat) (cs : List Column) := frame n cs (pack cs).1 (pack cs).2

/-- Check the whole record's numeric and positional shape before packing. -/
def emitRecord (l : Limits) (fs : List Declaration) (n : Nat) (cs : List Column) :
    Except Error KBytes :=
  if fs.length > l.fields then .error (.limit .fields)
  else if n > l.rows then .error (.limit .rows)
  else if n ≥ 2^63 then .error (.malformed .flatbuffer)
  else if metadataSize fs.length > l.metadataBytes then .error (.limit .metadataBytes)
  else if metadataSize fs.length ≥ 2^31 then .error (.malformed .metadataLength)
  else if cs.map Column.field ≠ fs ∨ ¬ ∀ c ∈ cs, c.Shape n then .error (.malformed .batchLayout)
  else if bodyExtent n cs > l.bodyBytes then .error (.limit .bodyBytes)
  else if bodyExtent n cs ≥ 2^63 then .error (.malformed .bodyLength)
  else
    let p := pack cs
    StreamWriter.emitFrame l (message n cs p.1 p.2.len) p.2

/-- Adjacent eight-byte-padded buffers, including a descriptor for omitted
all-valid bitmaps. Extra gaps and trailing body bytes are outside this profile. -/
def readColumns (body : KBytes) (n pos : Nat) :
    List Declaration → List FieldNode → List Buffer → Option (List Column)
  | [], [], [] => if pos = body.len then some [] else none
  | field :: fs, node :: ns, bit :: val :: ds => do
    let stop := val.offset + padded val.length
    if ¬ WidthOK field.width ∨ node.length ≠ n ∨ bit.offset ≠ pos ∨
        (bit.length ≠ 0 ∧ bit.length ≠ (n + 7) / 8) ∨
        val.offset ≠ pos + padded bit.length ∨ val.length ≠ field.width * n ∨
        stop > body.len then none
    else
      let bitmap := body.slice bit.offset bit.length
      let data := body.slice val.offset val.length
      let slots ← (List.range n).mapM (readSlot field bitmap data)
      if node.nullCount ≠ slots.countP Option.isNone then none
      else
        let tail ← readColumns body n stop fs ns ds
        return ⟨field, slots⟩ :: tail
  | _, _, _ => none

structure Result where
  rows : Nat
  columns : List Column
  next : Nat
  deriving DecidableEq

/-- Read exactly one record at the original cursor. EOS is not a batch. -/
def readRecord (l : Limits) (fs : List Declaration) (input : KBytes) (start : Nat) :
    Except Error Result := do
  if !input.wf then throw (.malformed .source)
  let .metadata size ← readEnvelope l input start | throw (.malformed .schemaOrder)
  let m ← readMessage l (input.slice (start + 8) size)
  let .recordBatch b := m.header | throw (.malformed .schemaOrder)
  let pos := start + 8 + size
  let body ← readBody l input pos m.bodyLength
  let some cs := readColumns body b.rowCount 0 fs b.nodes b.buffers | throw (.malformed .batchLayout)
  return ⟨b.rowCount, cs, pos + m.bodyLength⟩

def octets (bs : List UInt8) (pos size : Nat) := (bs.drop pos).take size

/-- Independent octet evidence. Masked data and padding bytes are unconstrained. -/
def Cells (c : Column) (bits data : List UInt8) : Prop :=
  ∀ i (h : i < c.slots.length),
    (if bits.length = 0 then some true else
      bits[i / 8]?.map fun b => b.toNat.testBit (i % 8)) = some c.slots[i].isSome ∧
    ∀ v, c.slots[i] = some v → octets data (c.field.width * i) c.field.width = v.toList

/-- Walk the original schema order, advancing over both aligned extents.
The last descriptor consumes the remainder of the body. -/
inductive BodyWire (bs : List UInt8) (n : Nat) : Nat → List Column → List Buffer → Prop
  | nil : BodyWire bs n bs.length [] []
  | cons (pos k : Nat) (c : Column) {cs ds}
      (shape : c.Shape n) (bitmap : k = 0 ∨ k = (n + 7) / 8)
      (cells : Cells c (octets bs pos k) (octets bs (pos + padded k) (c.field.width * n)))
      (tail : BodyWire bs n (pos + padded k + padded (c.field.width * n)) cs ds) :
      BodyWire bs n pos (c :: cs)
        (⟨pos, k⟩ :: ⟨pos + padded k, c.field.width * n⟩ :: ds)

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record
