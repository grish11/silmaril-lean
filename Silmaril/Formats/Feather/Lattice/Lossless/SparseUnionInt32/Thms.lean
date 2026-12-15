module

public import Silmaril.Formats.Feather.Lattice.Lossless.SparseUnionInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.Read

/-! Exact agreement after independent admission. A semantic observation
keeps the complete ordered schema, height and selected arm/value pairs.
It omits batch cuts and the contents of inactive and masked slots.
Admission still binds every original block and both complete arms. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.SparseUnionInt32

open Silmaril.Relational V2.SparseUnionInt32
open Arrow.ListInt32 hiding Field
open V2.SparseUnionInt32.File (parents children)

/-- The singleton schemas differ even if both files have no records. -/
theorem schema_ne_dense (s : File.Observed) (d : V2.DenseUnionInt32.File.Observed) :
    sparseSchema (observe s).schema ≠ denseSchema (Lossless.DenseUnionInt32.observe d).schema := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

/-- A selected null still identifies its arm. -/
theorem row_eq (a b : V2.SparseUnionInt32.Row) :
    a = b ↔ a.arm = b.arm ∧ a.value = b.value := by
  cases a; cases b; simp

/-- Each selection contributes one row. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.height out

/-- There is no outer null, even at a selection of a null child. -/
theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = (flat out).map some :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.slots out i

/-- All three names and the ordered code pair remain significant even
with no records. Comparison preserves row order and multiplicity. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.same_iff a b

/-- Each checked copy retains the entire Union field and its tagged selections.
Zero projected columns still retain the original parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = (flat out).map some :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.projection out p

/-- At equal positive widths, projected observations agree exactly when the
original observations agree.
With zero projected columns only the heights must agree. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover every original batch and indexed result, including empty cuts. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.native h

/-- The reader converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.admitted_iff w

/-- Compare successful reads after both independent admissions. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.common_iff left right

/-- The whole read charges all parents and both physical child lengths. -/
theorem bounds (h : Admitted limits input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren ∧
      children a.batches = 2 * (observe a).rowCount :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.bounds h

/-- Agreement forces equal physical child counts even across different cuts. -/
theorem children_eq_of_agreement (left : Admitted limits input a) (right : Admitted other data b)
    (eq : observe a = observe b) : children a.batches = children b.batches := by
  rw [(bounds left).2.2, (bounds right).2.2, eq]

/-- Each original cut has full-length arms and complete words even at
inactive or masked slots. RowsAt binds each selector and selected value. -/
theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {i size : Nat} {block : Arrow.FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.rows.length = l.parent.length ∧ x.childCount = 2 * x.rows.length ∧
      l.left.length = x.rows.length ∧ l.right.length = x.rows.length ∧
      4 * x.rows.length ≤ (Arrow.Body.sliceBuffer body l.leftData).len ∧
      4 * x.rows.length ≤ (Arrow.Body.sliceBuffer body l.rightData).len ∧
      RowsAt a.field l body x.rows :=
  Proofs.Formats.Feather.Lattice.Lossless.SparseUnionInt32.physical w h pos fr sz

end Silmaril.Formats.Feather.Lattice.Lossless.SparseUnionInt32
