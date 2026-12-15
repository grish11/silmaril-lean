module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.File.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.File.Index

/-! Conditional DATE64 readback on the original uncompressed file.
Index and record checks use the same IPC limits. There is no aggregate
row or cell check in DateFile. The traversal below uses List.mapM on
the existing record reader and preserves one observation per block. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.File

open Arrow

variable {limits : Limits} {input : KBytes} {name : String}
  {block : FileBlock} {xs : Millis} {n : Nat}

/-- Independent file structure suffices for the complete native index.
No block envelope or payload witness is needed. -/
theorem read_index (w : IndexAt limits input name) :
    ∃ ix, DateFile.readIndex limits input = .ok ix ∧ ix.span = w.span ∧
      ix.schemaSize = w.schemaSize ∧ ix.field = field name ∧ ix.blocks = w.blocks :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.read_index w

/-- Exact signed day quotients and nulls at the selected position.
Apply `Date64.recover` to recover its nullable milliseconds. -/
theorem indexed_iff (w : IndexAt limits input name) (pos : w.blocks[n]? = some block)
    (r : BlockAt limits input block xs) (ds : DateValues.Column) :
    (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok (some ds) ↔
      List.Forall₂ CivilSlot xs ds :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.indexed_iff w pos r ds

/-- Only present words of the selected physical record must denote
whole days. Unvisited records may be malformed. -/
theorem accepted_iff (w : IndexAt limits input name) (pos : w.blocks[n]? = some block)
    (r : BlockAt limits input block xs) :
    (∃ ds, (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok (some ds)) ↔
      WholeDays xs :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.accepted_iff w pos r

/-- An out-of-range lookup succeeds with no batch. -/
theorem absent_iff (w : IndexAt limits input name) :
    (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok none ↔
      w.blocks[n]? = none :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.absent_iff w

/-- The ordered traversal retains every batch cut, including empty batches. -/
theorem traversal_iff (w : IndexAt limits input name) {batches : List Millis}
    (records : List.Forall₂ (fun b ys => Nonempty (BlockAt limits input b ys)) w.blocks batches)
    (dates : List DateValues.Column) :
    w.blocks.mapM (DateFile.readRecord limits input (field name)) = .ok dates ↔
      List.Forall₂ (List.Forall₂ CivilSlot) batches dates :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.traversal_iff w records dates

/-- With all physical records witnessed, traversal succeeds exactly
when all present values in every batch are day-aligned. -/
theorem traversal_accepted_iff (w : IndexAt limits input name) {batches : List Millis}
    (records : List.Forall₂ (fun b ys => Nonempty (BlockAt limits input b ys)) w.blocks batches) :
    (∃ dates, w.blocks.mapM (DateFile.readRecord limits input (field name)) = .ok dates) ↔
      ∀ ys ∈ batches, WholeDays ys :=
  Proofs.Formats.Feather.V2.Temporal.Date64.File.traversal_accepted_iff w records

end Silmaril.Formats.Feather.V2.Temporal.Date64.File
