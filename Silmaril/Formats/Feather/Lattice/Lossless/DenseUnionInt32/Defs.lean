module

public import Silmaril.Formats.Feather.V2.DenseUnionInt32.File.Defs
public import Silmaril.Semantics.Relational.Scan.Defs

/-! Semantic Scan of the bounded uncompressed V5 [Dense Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L860-L889).
Every slot selects one arm, even when the selected value is null. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32

open Silmaril.Relational V2.DenseUnionInt32
open Arrow.ListInt32 hiding Field

/-- The parent name labels the column. The Union tag carries the ordered
names and explicit codes of its two nullable signed Int32 arms. -/
inductive Kind where
  | denseUnionInt32 (leftName rightName : String) (leftId rightId : Nat)
  deriving DecidableEq, Repr

abbrev Selection := Arm × Option Int32

def Value (_ : Kind) : Type := Selection

abbrev Observation := Scan.Observation String Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .denseUnionInt32 f.leftName f.rightName f.leftId f.rightId)⟩

/-- Erase only the physical offset in a native row. -/
def selection (r : V2.DenseUnionInt32.Row) : Selection := (r.arm, r.value)

/-- Preserve every selection in order. Reusing a slot and selecting
separate equal slots of the same arm can give the same sequence. -/
def flat (out : File.Observed) : List Selection :=
  (out.batches.flatMap Batch.rows).map selection

/-- Scan's outer Option is always present. Nullness belongs to the
selected child and never erases its arm. -/
def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => (flat out).map some, fun _ => List.length_map ..⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- Independent original index, ordered blocks and cumulative budgets.
Charge both complete child arrays, including every unselected slot. -/
def Admitted (limits : Stream.Limits) (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
    V2.ListInt32.File.Budget limits (File.parents out.batches) (File.children out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32
