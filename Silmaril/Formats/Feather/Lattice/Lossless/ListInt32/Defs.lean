module

public import Silmaril.Formats.Feather.V2.ListInt32.File.Defs
public import Silmaril.Semantics.Relational.Scan.Defs

/-! Typed Scan of a nullable List with one nullable signed Int32 child.
The [List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L556)
allows arbitrary child spans under null parents. Only the ordered logical
parent slots enter Scan. File admission still checks all physical children. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ListInt32

open Silmaril.Relational Arrow.ListInt32 V2.ListInt32

/-- The parent name is the column identity. The child name belongs to
the nested type, including when there are no records. -/
inductive Kind where
  | listInt32 (childName : String)
  deriving DecidableEq, Repr

/-- Scan supplies the outer Option. A present list may contain nulls. -/
def Value (_ : Kind) : Type := List (Option Int32)

abbrev Observation := Scan.Observation String Value

/-- The source has width one. A projection can copy it any number of times. -/
def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .listInt32 f.childName)⟩

def flat (out : Stream.Observed) : List Stream.Row :=
  out.batches.flatMap Stream.Batch.rows

def columns (out : Stream.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : Stream.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : Stream.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- The complete independent index and every original record, in order.
The second budget counts child slots before either mask is applied. -/
def Admitted (limits : Stream.Limits) (input : KBytes) (out : Stream.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc input) ix.blocks out.batches ∧
    File.Budget limits (File.parents out.batches) (File.children out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.ListInt32
