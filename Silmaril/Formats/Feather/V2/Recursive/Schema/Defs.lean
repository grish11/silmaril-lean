module

public import Silmaril.Formats.Arrow.RecursiveSchema.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs

/-! Original Schema bytes for the signed recursive V5 reader.
The [type union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L477)
distinguishes Int, List and Struct. The reader supports only signed
32- and 64-bit Int leaves, little endianness and empty metadata/features. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.Schema

open Arrow.RecursiveSchema V1.FlatBuffers Temporal
open V1 (FBTable)

inductive PayloadAt (s : KBytes) (t : FBTable) : Wire.Kind → Prop where
  | int32 : t.slots ≤ 2 → ScalarField s t 0 4 32 → ScalarField s t 1 1 1 → PayloadAt s t .int32
  | int64 : t.slots ≤ 2 → ScalarField s t 0 4 64 → ScalarField s t 1 1 1 → PayloadAt s t .int64
  | list : t.slots = 0 → PayloadAt s t .list
  | struct : t.slots = 0 → PayloadAt s t .struct

/-- [Field](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L520-L542)
may omit its name. The recursive reader preserves absence distinctly from
an empty string. An omitted nullable flag means false. The parser does
not enforce the additional [Struct field name requirement](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L768-L779). -/
structure HeaderAt (s : KBytes) (t p : FBTable) (h : Wire.FieldHeader) : Prop where
  layout : TableAt s t
  shape : t.slots ≤ 7
  name : Metadata.TextAt s t 0 h.name
  nullable : ScalarField s t 1 1 (if h.nullable then 1 else 0)
  tag : ScalarField s t 2 1 h.kind.tag
  typeRef : RefField s t 3 (some p.start)
  typeLayout : TableAt s p
  payload : PayloadAt s p h.kind
  dictionary : FieldAbsent s t 4
  children : Metadata.VectorAt s t 5 4 4 h.childrenFirst h.childrenCount
  custom : Metadata.EmptyVector s t 6 4

/-- In order, bind every four-byte vector word to its own target. The last
indices measure maximum path length and total field occurrences. Sharing a
target table does not reduce either subtree's charge. -/
inductive FieldsAt (s : KBytes) : Nat → List Field → Nat → Nat → Prop where
  | nil {word} : FieldsAt s word [] 0 0
  | cons {word t p name nullable kind first children rest cd cu rd ru} :
      UOffset s word t.start →
      HeaderAt s t p ⟨name, nullable, kind, first, children.length⟩ →
      FieldsAt s first children cd cu → FieldsAt s (word + 4) rest rd ru →
      FieldsAt s word (.node name nullable kind children :: rest) (max (cd + 1) rd) (cu + 1 + ru)

/-- Keep arity separate from geometry, so a fully bound tree may still
be refused. List requires one child, Int none. Struct admits any count. -/
inductive Arity : List Field → Prop where
  | nil : Arity []
  | cons {name nullable kind children rest} :
      validArity kind children.length = true → Arity children → Arity rest →
      Arity (.node name nullable kind children :: rest)

/-- Reusable Schema table contents independent of the enclosing Message.
The enclosing table reference and layout are supplied separately. -/
structure SchemaAt (s : KBytes) (t : FBTable) (schema : Schema) (depth used : Nat) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first schema.fields.length
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  fields : FieldsAt s first schema.fields depth used

def MessageAt (ipc : Arrow.Limits) (s : KBytes) (schema : Schema) (depth used : Nat) : Prop :=
  ∃ msg : Metadata.MessageAt ipc s 1 0, Nonempty (SchemaAt s msg.payload schema depth used)

structure FrameAt (ipc : Arrow.Limits) (input : KBytes) (size : Nat)
    (schema : Schema) (depth used : Nat) : Prop where
  source : input.wf = true
  envelope : Arrow.EnvelopeWire ipc input.toList 0 (.metadata size)
  message : MessageAt ipc (input.slice 8 size) schema depth used

end Silmaril.Formats.Feather.V2.Recursive.Schema
