module

public import Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.Read

/-! Exact logical equality after independent admission. Batches stay
separate in the native result. Scan records neither their boundaries
nor masked physical words. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32

open Silmaril.Relational V2.FixedSizeListInt32
open Arrow.ListInt32 hiding Field
open V2.ListInt32.File (parents children)

/-- Even identical names and empty observations cannot identify the
fixed-size field with the variable List type. -/
theorem schema_ne_variable (f : Field) (g : Arrow.ListInt32.Field) :
    schema f ≠ variableSchema g :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.schema_ne_variable f g

/-- Flattening counts parent slots, including null lists. -/
theorem height (out : File.Observed) : (observe out).rowCount = parents out.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.height out

/-- Both names and the normalized list size are significant even with
no records or no present parents. Present lists compare by ordered
nullable children. -/
theorem same_iff (a b : File.Observed) :
    observe a = observe b ↔ a.field = b.field ∧
      parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.same_iff a b

/-- Each checked position copies the nested type and all its cells.
Selecting no positions still preserves the total parent height. -/
theorem projection (out : File.Observed) (p : Scan.Projection (schema out.field)) :
    (project out p).schema = schema out.field p.width ∧
    (project out p).rowCount = parents out.batches ∧
    ∀ i, (AlignedColumns.ofRows (project out p).rows).values i = flat out :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.projection out p

/-- There is only one source ordinal. Nonempty projections of equal
width reflect logical equality. With zero projected columns only height
survives, whereas a column of size-zero lists retains its type and masks. -/
theorem project_iff (a b : File.Observed)
    (p : Scan.Projection (schema a.field)) (q : Scan.Projection (schema b.field)) :
    project a p = project b q ↔ p.width = q.width ∧
      parents a.batches = parents b.batches ∧ (p.width = 0 ∨ observe a = observe b) :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.project_iff a b p q

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

/-- Recover the complete native trace, including empty batches,
original offsets and physical child counts, and every indexed result. -/
theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok (a.batches[i]?.map fun x => (a.field, x)) :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.native h

/-- The converse requires independent index evidence. -/
theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.admitted_iff w

/-- Compare actual reads only after both physical admissions. Equal
logical observations may have different cuts, padding and masked words. -/
theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.common_iff left right

/-- Every present list has exactly the size retained in the Scan tag. -/
theorem present_length (h : Admitted limits input a) {xs : List (Option Int32)}
    (visible : some xs ∈ flat a) : xs.length = a.field.listSize :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.present_length h visible

/-- Equal height and list size force equal physical child counts
regardless of visibility, even when the size or height is zero. -/
theorem physical_count (h : Admitted limits input a) :
    children a.batches = (observe a).rowCount * a.field.listSize :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.physical_count h

/-- Equal admitted observations always charge the same number of child slots. -/
theorem same_children (left : Admitted limits input a) (right : Admitted other data b)
    (eq : observe a = observe b) : children a.batches = children b.batches :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.same_children left right eq

/-- An indexed child payload shorter than the complete word extent
rules out admission even if the missing bytes would be masked. -/
theorem storage (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {block : Arrow.FileBlock} (mem : block ∈ ix.blocks) {layout : Layout}
    (frame : FrameAt { ipc := limits.ipc } input block.offset (block.metadataLength - 8) block.bodyLength layout) :
    4 * layout.child.length ≤
      (Arrow.Body.sliceBuffer (input.slice (block.offset + block.metadataLength) block.bodyLength)
        layout.childValues).len :=
  Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.storage w h mem frame

end Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32
