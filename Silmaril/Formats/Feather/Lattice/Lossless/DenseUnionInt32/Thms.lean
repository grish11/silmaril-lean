module

public import Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.Read

/-! Exact agreement after independent admission. A semantic observation
keeps the complete ordered schema, height and selected arm/value pairs.
It omits offsets, unused storage and batch cuts. The original native
read and its limits still account for all three. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32

open Silmaril.Relational V2.DenseUnionInt32
open Arrow.ListInt32 hiding Field
open V2.DenseUnionInt32.File (parents children)

/-- Equal child values, including nulls, agree only on the same arm. -/
theorem selection_eq (a b : V2.DenseUnionInt32.Row) :
    selection a = selection b ↔ a.arm = b.arm ∧ a.value = b.value := by
  simp [selection]

/-- Every selection contributes one row, even if several share an offset. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.height out

/-- There is no outer null, even at a selection of a null child. -/
theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = (flat out).map some :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.slots out i

/-- All three names and the ordered code pair remain significant even
with no records. Comparison preserves row order and multiplicity. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.same_iff a b

/-- Each checked copy retains the entire Union field and its tagged selections.
Zero projected columns still retain the original parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = (flat out).map some :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.projection out p

/-- At equal positive widths, projected observations agree exactly when the
original observations agree.
With zero projected columns only the heights must agree. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover every original batch and indexed result, including empty cuts. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.native h

/-- The reader converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.admitted_iff w

/-- Compare successful reads after both independent admissions. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.common_iff left right

/-- The whole read charges all parents and both physical child lengths. -/
theorem bounds (h : Admitted limits input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.bounds h

/-- Bind the original indexed frame to its native cut, ordered selections with original offsets,
and both complete arm spans, including unselected and masked words. -/
theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {i size : Nat} {block : Arrow.FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.rows.length = l.parent.length ∧ x.childCount = l.left.length + l.right.length ∧
      4 * l.left.length ≤ (Arrow.Body.sliceBuffer body l.leftData).len ∧
      4 * l.right.length ≤ (Arrow.Body.sliceBuffer body l.rightData).len ∧
      RowsAt a.field l body x.rows :=
  Proofs.Formats.Feather.Lattice.Lossless.DenseUnionInt32.physical w h pos fr sz

end Silmaril.Formats.Feather.Lattice.Lossless.DenseUnionInt32
