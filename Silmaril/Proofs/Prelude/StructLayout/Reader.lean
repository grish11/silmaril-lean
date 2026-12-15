module

public import Silmaril.Prelude.StructLayout.Reader.Defs
public import Silmaril.Prelude.StructLayout.Recovery.Thms

namespace Silmaril.Proofs.Prelude.StructLayout

open Silmaril.StructLayout

variable {S : Type} {m : Mode} {L : Schema S m} (R : Reader L)
variable {x : m.Input S} {s : S} {b : ByteArray}

public theorem decode (hx : L.planAt x = L.planFor s) (len : b.size = L.byteLength s)
    (hd : ∀ i, Blob.segment? (L.span s i) b = some ((L.field i).encode s)) :
    R.decode? x b = some s := by
  unfold Reader.decode?
  unfold Schema.byteLength at len
  rw [hx, ite_eq_left len, ← R.roundtrip s]
  apply congrArg R.build?
  funext i
  have row : L.row x i = L.row (m.input s) i := by
    apply (L.row_iff (m.input s) i _).mp
    change (i, _) ∈ (L.planFor s).rows
    rw [← hx]
    exact L.row_mem x i
  rw [row, ← Schema.span, hd, Option.bind_some]
  exact (R.decoder i).roundtrip _

public theorem decode_valid (hx : L.planAt x = L.planFor s)
    (h : L.Valid s (Blob.ofBytes b)) (hd : L.UniqueFields s) :
    R.decode? x b = some s := by
  apply decode R hx ((Blob.length_ofBytes _).symm.trans h.1)
  intro i
  obtain ⟨a, cut, ha⟩ := h.2 i _ (L.row_mem _ i)
  rw [hd i a ha] at cut
  simpa only [Blob.segment, Blob.out_ofBytes, Schema.span] using cut

end Silmaril.Proofs.Prelude.StructLayout
