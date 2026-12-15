module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal.Admission
import Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal.Prefix

/-! Whole-file readback in original footer order. The
[IPC file layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553)
places EOS before the footer. The native index requires contiguous
aligned coverage, stronger than the recommended order. Cumulative rows
and slots limit what is committed, without bounding peak allocation. -/

public section

namespace Silmaril.Formats.Feather.V2.Recursive.File.Traversal

open Arrow (FileBlock)
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Position (IndexAt RecordAt Extents)

variable {limits : Limits} {cap : Counts} {schema : Schema} {input : KBytes}
  {b : FileBlock} {bs : List FileBlock} {x : Selected} {xs : List Selected}

/-- Each cut is both the original batch row count and the typed row
length. The slot charge sums every node, including masked descendants. -/
theorem record_facts (h : Binds limits schema input b x) :
    ∃ w : RecordAt limits schema input b.offset, Extents w ∧ x.next = b.endOffset ∧
      x.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧ x.slots ≤ limits.slots ∧
      x.observation.rowCount = w.record.rowCount ∧ w.record.rowCount ≤ limits.schema.ipc.rows ∧
      x.observation.rows.length = w.record.rowCount ∧
      ∀ row ∈ x.observation.rows, Arrow.RecursiveSchema.Batch.Rows.RowFits schema.fields row :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.record_facts h

/-- Resume on the very same index and limits with the completed prefix
and its exact usage. Nothing about the remaining payloads is assumed. -/
theorem resume {all tail : List FileBlock} (ix : IndexAt limits.schema input schema all)
    (split : all = bs ++ tail) (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs)) :
    read limits cap input = walk limits cap schema input ⟨total xs, xs.reverse⟩ tail :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.resume ix split h fit

/-- Independent original index and ordered semantic witnesses suffice.
Final total bounds also bound every prefix. -/
theorem whole_eq (ix : IndexAt limits.schema input schema bs)
    (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs)) :
    read limits cap input = .ok ⟨schema, xs, total xs⟩ :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.whole_eq ix h fit

/-- Characterize all successes given independent index and structural
record evidence. Semantic admission and whole-file limits remain to be checked. -/
theorem whole_iff (ix : IndexAt limits.schema input schema bs) (frames : Framed limits schema input bs)
    (out : Observed) :
    read limits cap input = .ok out ↔
      out.schema = schema ∧ Ordered limits schema input bs out.batches ∧
        out.used = total out.batches ∧ Fits cap out.used :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.whole_iff ix frames out

/-- Every original block contributes one cut, even when its length is zero. -/
theorem cut_lengths (h : Ordered limits schema input bs xs) :
    (total xs).records = bs.length ∧ cuts xs = xs.map (fun x => x.observation.rows.length) :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.cut_lengths h

/-- Agreement at every ordinal, including missing ordinals. Indexed
reads do not require that these records fit any cumulative cap. -/
theorem indexed (ix : IndexAt limits.schema input schema bs)
    (h : Ordered limits schema input bs xs) (i : Nat) :
    readAt limits input i = .ok (xs[i]?.map fun x => (schema, x)) :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.indexed ix h i

/-- A partition preserves usage when the second part starts with the
first part’s counters. -/
theorem total_append (xs ys : List Selected) : total (xs ++ ys) = (total xs).add ys :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.total_append xs ys

/-- The final cursor is the original EOS position, even without records.
The marker is checked by readIndex, never scanned again by walk. -/
theorem terminal (ix : IndexAt limits.schema input schema bs) (h : Ordered limits schema input bs xs) :
    cursor (16 + ix.size) xs + 8 = ix.span.start ∧
      Arrow.EnvelopeWire limits.schema.ipc input.toList (cursor (16 + ix.size) xs) .eos :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.terminal ix h

/-- Global index refusal precedes every candidate and commits nothing. -/
theorem index_error {e : File.Error} (bad : readIndex limits.schema input = .error e) :
    read limits cap input = .error (.index e) :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.index_error bad

/-- Without physical admission a structurally witnessed candidate
cannot commit. A wrong extent may fail before semantic decoding. -/
theorem semantic_refusal {u : Counts} (room : u.records < cap.records)
    (w : RecordAt limits schema input b.offset) (bad : ¬ ∃ p, w.Physical p) :
    ∃ e, Refusal limits cap schema input u b (.source e) :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.semantic_refusal room w bad

/-- Retain exactly the completed prefix, charges, failing ordinal,
original block and cause. File.extent_error supplies a source refusal
from independent geometry. No suffix payload witness is needed. -/
theorem stopped {all tail : List FileBlock} {why : Cause} (ix : IndexAt limits.schema input schema all)
    (split : all = bs ++ b :: tail) (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs))
    (bad : Refusal limits cap schema input (total xs) b why) :
    read limits cap input = .error (.stopped ⟨schema, xs, total xs⟩ b why) ∧
      (total xs).records = bs.length ∧ b.offset = cursor (16 + ix.size) xs :=
  Proofs.Formats.Feather.V2.Recursive.File.Traversal.stopped ix split h fit bad

end Silmaril.Formats.Feather.V2.Recursive.File.Traversal
