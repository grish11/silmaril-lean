module

public import Silmaril.Formats.Feather.V2.ByteView.File.Defs
public import Silmaril.Semantics.Relational.Scan.Defs

/-! Logical observation of the singleton [BinaryView and Utf8View](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L477)
file profile. Native records keep their original blocks and variadic
descriptors. Logical binary equality compares octets across byte trees. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ByteView

open Silmaril.Relational Arrow.BinaryView.Schema V2.ByteView

/-- Field name and declared nullability. The view kind is independently
retained by the dependent Scan schema. -/
abbrev Label := String × Bool

def Value : Kind → Type
  | .binary => List UInt8
  | .utf8 => String

abbrev Observation := Scan.Observation Label Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema Label Kind :=
  ⟨width, fun _ => ((f.name, f.nullable), f.kind)⟩

def logical : (k : Kind) → Values k → List (Option (Value k))
  | .binary, xs => xs.map (Option.map KBytes.toList)
  | .utf8, xs => xs

/-- Select a column of the given kind. Every admitted record has the
exact file field, so the other-kind branch is unreachable there. -/
def piece (k : Kind) (rec : File.Record) : List (Option (Value k)) :=
  if h : rec.field.kind = k then h ▸ logical rec.field.kind rec.values else []

def flat (out : File.Observed) : List (Option (Value out.field.kind)) :=
  out.batches.flatMap (piece out.field.kind)

def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

def size : (k : Kind) → Value k → Nat
  | .binary, xs => xs.length
  | .utf8, s => s.utf8ByteSize

/-- Count every present occurrence, including repeated references.
Null and present empty both cost zero bytes but remain distinct slots. -/
def visible (k : Kind) (xs : List (Option (Value k))) : Nat :=
  (xs.map fun x => (x.map (size k)).getD 0).sum

def Admitted (ipc : Arrow.Limits) (limits : Arrow.BinaryView.Column.Limits)
    (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix, Nonempty (File.IndexAt ipc input ix) ∧ File.Ordered ipc limits input ix out

end Silmaril.Formats.Feather.Lattice.Lossless.ByteView
