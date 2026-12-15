module

public import Silmaril.Formats.Feather.V2.ByteView.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView
open Temporal.Metadata

variable {ipc : Limits} {s : KBytes} {length rows total first cap : Nat}

private theorem vectors (w : VectorsAt ipc s length rows total first) :
    batchVectors ipc s (view w.msg.payload) = .ok ⟨rows, w.nodes, 1, w.regions, total⟩ := by
  simp [batchVectors, shape w.shape, number w.count w.msg.layout.objectBounds.2, w.signed,
    Nat.not_lt.mpr w.budget, elements w.nodeVector, elements w.bufferVector, check,
    bind, Except.bind, pure, Except.pure]

private theorem region {base i : Nat} {b : Buffer} (r : RegionAt s (base + 16 * i) b) :
    readBufferAt s base i = .ok b := by
  simp [readBufferAt, long r.1, long r.2, bind, Except.bind, pure, Except.pure]

variable {m : BinaryView.BatchMetadata s cap}

private theorem data_eq (w : MetadataAt ipc m) :
    Vector.ofFnM (fun i : Fin m.dataCount =>
      (readBufferAt s w.regions (2 + i.val)).mapError BinaryView.MetadataError.metadata) = .ok m.data := by
  have point (i : Fin m.dataCount) :
      (readBufferAt s w.regions (2 + i.val)).mapError BinaryView.MetadataError.metadata =
        pure m.data[i.val] := by rw [region (w.data i)]; rfl
  simp only [point, Vector.ofFnM_pure, Vector.ofFn_getElem]
  rfl

public theorem metadata_eq (w : MetadataAt ipc m) :
    BinaryView.readBatchMetadata ipc cap s = .ok m := by
  have node : readNodeAt s w.nodes 0 = .ok m.node := by
    simp [readNodeAt, long w.node.1, long w.node.2, bind, Except.bind, pure, Except.pure]
  have validity : readBufferAt s w.regions 0 = .ok m.validity := region w.validity
  have views : readBufferAt s w.regions 1 = .ok m.views := region w.views
  simp only [BinaryView.readBatchMetadata, message_at w.msg (by decide), vectors w.toVectorsAt,
    Nat.not_lt.mpr w.fields, absent w.compression, elements w.variadic, ne_eq, not_true_eq_false,
    ↓reduceIte, Except.mapError, bind, Except.bind]
  split
  · rename_i no
    rw [m.countWord] at no
    cases no
  · rename_i n eq
    have same := Option.some.inj (eq.symm.trans m.countWord)
    subst n
    have data := data_eq w
    unfold Except.mapError at data
    simp [m.signedCount, m.countWithin, node, validity, views, data, pure, Except.pure]

public theorem count_error (w : VectorsAt ipc s length rows total first) {n : Nat}
    (word : s.readLE first 8 = some n) (bad : ¬ (n < 2^63 ∧ n ≤ cap ∧ total = 2 + n)) :
    BinaryView.readBatchMetadata ipc cap s =
      .error (if 2^63 ≤ n then .negativeCount else if cap < n then .dataBufferLimit
        else .descriptorCount (2 + n) total) := by
  simp only [BinaryView.readBatchMetadata, message_at w.msg (by decide), vectors w,
    Nat.not_lt.mpr w.fields, absent w.compression, elements w.variadic, ne_eq, not_true_eq_false,
    ↓reduceIte, Except.mapError, bind, Except.bind]
  split
  · rename_i no
    rw [word] at no
    cases no
  · rename_i count eq
    have same := Option.some.inj (eq.symm.trans word)
    subst count
    by_cases signed : n < 2^63
    · by_cases ok : n ≤ cap
      · have mismatch : total ≠ 2 + n := fun h => bad ⟨signed, ok, h⟩
        simp [signed, ok, mismatch, Nat.not_le.mpr signed, Nat.not_lt.mpr ok]
        rfl
      · simp [signed, ok, Nat.not_le.mpr signed, Nat.lt_of_not_ge ok]
        rfl
    · simp [signed, Nat.le_of_not_gt signed]
      rfl

end Silmaril.Proofs.Formats.Feather.V2.ByteView
