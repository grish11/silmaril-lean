module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.ListInt32.Defs

/-! Typed Scan for one nullable FixedSizeList of nullable signed Int32.
The [fixed-size layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L733-L765)
reserves the full child span even when the parent bit is clear.
Only the ordered nullable slots enter the logical observation. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32

open Silmaril.Relational V2.FixedSizeListInt32
open Arrow.ListInt32 hiding Field
open V2.ListInt32.File (Budget parents children)

/-- The parent name is the column identity. The nested type retains
the child name and normalized size. The variable List constructor
is used only to compare schema tags. -/
inductive Kind where
  | fixedSizeListInt32 (childName : String) (listSize : Nat)
  | variableList (kind : Lossless.ListInt32.Kind)
  deriving DecidableEq, Repr

/-- Scan supplies the outer Option. A present list may contain nulls. -/
def Value (_ : Kind) : Type := List (Option Int32)

abbrev Observation := Scan.Observation String Value

/-- The source has width one. A projection can copy it any number of times. -/
def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .fixedSizeListInt32 f.childName f.listSize)⟩

/-- Embed the existing variable List schema for comparison only. -/
def variableSchema (f : Arrow.ListInt32.Field) : Scan.Schema String Kind :=
  let source := Lossless.ListInt32.schema f
  ⟨source.width, fun i => ((source.kind i).1, .variableList (source.kind i).2)⟩

def flat (out : File.Observed) : List Stream.Row :=
  out.batches.flatMap Stream.Batch.rows

def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- The complete independent index and every original record, in order.
The second budget counts child slots before either mask is applied. -/
def Admitted (limits : Stream.Limits) (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc ix.field.listSize input) ix.blocks out.batches ∧
    Budget limits (parents out.batches) (children out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32
