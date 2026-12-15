module

public import Silmaril.Formats.Feather.Lattice.Lossless.ListInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ListInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ListInt32.Read

/-! Exact logical equality after independent admission. Batches stay
separate in the native result. Scan records neither their boundaries
nor masked physical words. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ListInt32

open Silmaril.Relational Arrow.ListInt32 V2.ListInt32

/-- Flattening counts parent slots, including null lists. -/
theorem height (out : Stream.Observed) : (observe out).rowCount = File.parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.height out

/-- Both names are significant even without any records. Present lists
compare by ordered nullable children, with no constraint on hidden spans. -/
theorem same_iff (a b : Stream.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      File.parents a.batches = File.parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.same_iff a b

/-- Each checked position copies the nested type and all its cells.
Selecting no positions still preserves the total parent height. -/
theorem projection (out : Stream.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = File.parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.projection out p

/-- There is only one source ordinal. Nonempty projections of equal
width reflect logical equality. At width zero only height survives. -/
theorem project_iff (a b : Stream.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      File.parents a.batches = File.parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : Stream.Observed}

/-- Recover the complete native trace, including empty batches,
original offsets and physical child counts, and every indexed result. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok (a.batches[i]?.map fun x => (a.field, x)) :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.native h

/-- The converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.admitted_iff w

/-- Compare actual reads only after both physical admissions. Equal
logical observations need not have equal cuts or child budgets. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ File.parents a.batches = File.parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.common_iff left right

/-- An indexed child payload shorter than the complete word extent
rules out admission even if the missing bytes would be masked. -/
theorem storage (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {block : Arrow.FileBlock} (mem : block ∈ ix.blocks) {layout : Stream.Layout}
    (frame : FrameAt { ipc := limits.ipc } input block.offset (block.metadataLength - 8) block.bodyLength layout) :
    4 * layout.child.length ≤
      (Arrow.Body.sliceBuffer (input.slice (block.offset + block.metadataLength) block.bodyLength)
        layout.childValues).len :=
  Proofs.Formats.Feather.Lattice.Lossless.ListInt32.storage w h mem frame

end Silmaril.Formats.Feather.Lattice.Lossless.ListInt32
