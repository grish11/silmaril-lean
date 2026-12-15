module

public import Silmaril.Formats.Feather.V2.SparseUnionInt32.File.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32.Defs

/-! Semantic Scan of the bounded uncompressed V5 [Sparse Union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L933-L938).
Every slot selects one arm, even when the selected value is null. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.SparseUnionInt32

open Silmaril.Relational V2.SparseUnionInt32
open Arrow.ListInt32 hiding Field

/-- The parent name labels the column. The Union tag carries the ordered
names and normalized codes of its two nullable signed Int32 arms. -/
inductive Kind where
  | sparseUnionInt32 (leftName rightName : String) (leftId rightId : Nat)
  deriving DecidableEq, Repr

def Value (_ : Kind) : Type := V2.SparseUnionInt32.Row

abbrev Observation := Scan.Observation String Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .sparseUnionInt32 f.leftName f.rightName f.leftId f.rightId)⟩

/-- Compare the two typed schemas locally without identifying their modes. -/
abbrev UnionKind := Kind ⊕ Lossless.DenseUnionInt32.Kind

def sparseSchema (s : Scan.Schema String Kind) : Scan.Schema String UnionKind :=
  ⟨s.width, fun i => ((s.kind i).1, .inl (s.kind i).2)⟩

def denseSchema (s : Scan.Schema String Lossless.DenseUnionInt32.Kind) : Scan.Schema String UnionKind :=
  ⟨s.width, fun i => ((s.kind i).1, .inr (s.kind i).2)⟩

/-- Keep the native rows verbatim. Each contains the arm and its nullable
Int32 at the same ordinal. Flatten only the batch boundaries. -/
def flat (out : File.Observed) : List V2.SparseUnionInt32.Row :=
  out.batches.flatMap Batch.rows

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

end Silmaril.Formats.Feather.Lattice.Lossless.SparseUnionInt32
