module

public import Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.Read

/-! Logical agreement keeps the RunEndEncoded field, height and nullable
values in order. Run boundaries and native batch cuts can differ. Equal
logical observations can require different physical child budgets. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32

open Silmaril.Relational V2.RunEndInt32
open Arrow.ListInt32 hiding Field
open V2.RunEndInt32.File (parents children)

/-- The encoded and plain Int32 schemas differ even at height zero. -/
theorem schema_ne_plain (out : File.Observed) (name : String) (xs : List (Option Int32)) :
    encodedSchema (observe out).schema ≠ plainSchema name xs := by
  intro eq
  have label := congrFun (eq_of_heq (PositionalSchema.mk.inj eq).2) (0 : Fin 1)
  cases congrArg Prod.snd label

/-- Count logical rows, including the entire span of every null run. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.height out

/-- The Scan option is the nullable logical value itself. -/
theorem slots (out : File.Observed) (i : Fin (observe out).schema.width) :
    (AlignedColumns.ofRows (observe out).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.slots out i

/-- The parent label remains significant even with no records.
Comparison preserves the order and multiplicity of the expanded rows. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.same_iff a b

/-- Each checked copy retains the encoded field and its nullable rows.
Zero projected columns still retain the original parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.projection out p

/-- At equal positive widths, projected observations agree exactly when the
original observations agree.
With zero projected columns only the heights must agree. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover every original batch and indexed result, including empty cuts. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok a.batches[i]? :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.native h

/-- The reader converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.admitted_iff w

/-- Compare successful reads after both independent admissions. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.common_iff left right

/-- The whole read charges all parents and both physical child lengths. -/
theorem bounds (h : Admitted limits input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren ∧
      children a.batches = 2 * File.runCount a.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.bounds h

/-- Hold IPC limits fixed and tighten the two cumulative caps. The only
possible result is the original native trace. Its physical cost depends
on the number of runs, even when several adjacent values agree. -/
theorem tighten_iff (h : Admitted limits input a) {n c : Nat}
    (rows : n ≤ limits.totalRows) (cells : c ≤ limits.totalChildren) :
    Admitted { limits with totalRows := n, totalChildren := c } input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ 2 * File.runCount a.batches ≤ c :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.tighten_iff h rows cells

/-- Each original block retains its physical runs and zero-based expansion.
The end and value arrays each store a word per run, including nulls. -/
theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {i size : Nat} {block : Arrow.FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.decoded.rows.length = l.parent.length ∧ x.childCount = 2 * x.decoded.runs.length ∧
      l.ends.length = x.decoded.runs.length ∧ l.values.length = x.decoded.runs.length ∧
      4 * x.decoded.runs.length ≤ (Arrow.Body.sliceBuffer body l.endData).len ∧
      4 * x.decoded.runs.length ≤ (Arrow.Body.sliceBuffer body l.valueData).len ∧
      RowsAt l body x.decoded :=
  Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.physical w h pos fr sz

end Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32
