module

public import Silmaril.Formats.Feather.V2.Dictionary.Updates.Defs

/-! Original uncompressed IPC dictionary value bodies. The singleton value
field is nullable Utf8 independently of the index field’s nullability.
[Dictionary entries](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1058-L1072)
may include nulls and duplicates. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Payload

open Arrow (Buffer FieldNode)
open Arrow.Dictionary (BatchMessage)
open Arrow.Dictionary.Stream (DictionaryValues)
open Arrow.Dictionary.Stream.Internal (valueField)
open Updates (Entry)

/-- Preserve the value tag before projecting the nullable strings. -/
def tagged (xs : DictionaryValues) : Arrow.Column := xs.map (Option.map Arrow.Value.utf8)

/-- An omitted bitmap marks all slots live. Otherwise read the LSB-first bit. -/
def Bit (bitmap : KBytes) (i : Nat) (live : Bool) : Prop :=
  if bitmap.toList.isEmpty then live = true
  else ∃ byte, bitmap.toList[i / 8]? = some byte ∧ live = byte.toNat.testBit (i % 8)

def Offset (offsets : KBytes) (i x : Nat) : Prop :=
  offsets.readLE (4 * i) 4 = some x ∧ x < 2^31

/-- Both endpoints are checked even under a null. Only live slots assert
equality to the UTF-8 encoding of a string. -/
def Slot (bitmap offsets data : KBytes) (i : Nat) (value : Option String) : Prop :=
  Bit bitmap i value.isSome ∧
  ∃ lo hi, Offset offsets i lo ∧ Offset offsets (i + 1) hi ∧ lo ≤ hi ∧ hi ≤ data.len ∧
    ∀ text, value = some text → (data.slice lo (hi - lo)).toByteArray = text.toByteArray

/-- The initial offset must exist even for zero entries. The native reader
permits unused leading and trailing bytes and extra offset storage. -/
structure ColumnAt (node : FieldNode) (bitmap offsets data : KBytes) (xs : DictionaryValues) : Prop where
  validity : Arrow.Body.BitmapExtent bitmap node.length
  storage : 4 * (node.length + 1) ≤ offsets.len
  initial : ∃ first, Offset offsets 0 first ∧ first ≤ data.len
  slots : List.Forall₂ (Slot bitmap offsets data) (List.range node.length) xs
  nulls : xs.countP Option.isNone = node.nullCount

/-- Geometry of one dictionary body. The complete padded extent must be
present. Exactly three ordered, aligned, nonoverlapping descriptors are
consumed, including empty descriptors that may share an offset. -/
structure Layout (ipc : Arrow.Limits) (input : KBytes) (start : Nat) (m : BatchMessage) where
  aligned : start % 8 = 0
  padded : m.bodyLength % 8 = 0
  cap : m.bodyLength ≤ ipc.bodyBytes
  extent : start + m.bodyLength ≤ input.len
  node : FieldNode
  bitmap : Buffer
  offsets : Buffer
  data : Buffer
  nodes : m.metadata.nodes = [node]
  buffers : m.metadata.buffers = [bitmap, offsets, data]
  fits : m.metadata.Fits [valueField] m.bodyLength

variable {ipc : Arrow.Limits} {input : KBytes} {start : Nat} {m : BatchMessage}

def Layout.window (_ : Layout ipc input start m) (b : Buffer) : KBytes :=
  Arrow.Body.sliceBuffer (input.slice start m.bodyLength) b

def Layout.column (w : Layout ipc input start m) : Arrow.Body.ColumnBuffers :=
  .utf8 (w.window w.bitmap) (w.window w.offsets) (w.window w.data)

def Layout.Values (w : Layout ipc input start m) (xs : DictionaryValues) : Prop :=
  ColumnAt w.node (w.window w.bitmap) (w.window w.offsets) (w.window w.data) xs

/-- Use the original Block and message from preflight. No reader result
or dictionary index is a component of the witness. -/
def ValuesAt (ipc : Arrow.Limits) (input : KBytes) (e : Entry) (xs : DictionaryValues) : Prop :=
  ∃ w : Layout ipc input (e.1.offset + e.1.metadataLength) e.2, w.Values xs

end Silmaril.Formats.Feather.V2.Dictionary.Payload
