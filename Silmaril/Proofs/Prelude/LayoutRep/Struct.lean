module

public import Silmaril.Prelude.LayoutRep.Struct.Defs

public section
namespace Silmaril.Proofs.Prelude.LayoutRep

open Silmaril.LayoutRep StructLayout
variable {S : Type} {m : Mode} {L : Schema S m} {x : S} {a b : ByteArray}

private theorem slice_size (p : Span) (h : p.Fits a.size) :
    (a.extract p.start p.stop).size = p.length := by
  rw [ByteArray.size_extract, Nat.min_eq_left h, Span.stop, Nat.add_sub_cancel_left]

private theorem slice_get (p : Span) (h : p.Fits a.size) {j : Nat} (hj : j < p.length) :
    (a.extract p.start p.stop).data[j]? = a.data[p.start + j]? := by
  have hh : p.stop ≤ a.data.size := h
  rw [ByteArray.data_extract, Array.getElem?_extract, Nat.min_eq_left hh, Span.stop,
    Nat.add_sub_cancel_left, ite_eq_left hj]

private theorem field_valid {i : L.Index} {r : OffsetSet.Placement.Row}
    (hv : L.Valid x (Blob.ofBytes a)) (hr : (i, r) ∈ (L.planFor x).rows) :
    r.span.Fits a.size ∧ (L.field i).Valid x (Blob.ofBytes (a.extract r.span.start r.span.stop)) := by
  obtain ⟨c, hc, valid⟩ := hv.2 i r hr
  simp only [Blob.segment, Blob.out_ofBytes, Blob.segment?] at hc
  split at hc
  · rename_i fits
    rw [Option.some.inj hc, Blob.ofBytes_out]
    exact ⟨fits, valid⟩
  · contradiction

theorem padding_irrel (fs : Members L) (hv : L.Valid x (Blob.ofBytes a))
    (hs : b.size = a.size) (ha : Agree (fs.mask x) a b) : L.Valid x (Blob.ofBytes b) := by
  refine ⟨(Blob.length_ofBytes b).trans (hs.trans ((Blob.length_ofBytes a).symm.trans hv.1)), ?_⟩
  intro i r hr
  obtain ⟨fits, valid⟩ := field_valid hv hr
  have fits' : r.span.Fits b.size := hs.symm ▸ fits
  refine ⟨Blob.ofBytes (b.extract r.span.start r.span.stop), ?_, ?_⟩
  · simp [Blob.segment, Blob.segment?, fits']
  apply (fs i).padding_irrel valid ((slice_size _ fits').trans (slice_size _ fits).symm)
  intro j hj hm
  rw [slice_size _ fits] at hj
  rw [slice_get _ fits hj, slice_get _ fits' hj]
  have hk : r.span.start + j < r.span.stop := Nat.add_lt_add_left hj _
  apply ha _ (Nat.lt_of_lt_of_le hk fits)
  apply List.any_eq_true.mpr
  exact ⟨(i, r), hr, by simp [shifted, hk, hm]⟩

theorem determined (fs : Members L) (h : ∀ i, (fs i).Determined)
    (ha : L.Valid x (Blob.ofBytes a)) (hb : L.Valid x (Blob.ofBytes b)) :
    Agree (fs.mask x) a b := by
  intro k _ marked
  obtain ⟨⟨i, r⟩, hr, inside⟩ := List.any_eq_true.mp marked
  simp only [shifted, Bool.and_eq_true, decide_eq_true_eq] at inside
  obtain ⟨⟨lo, hi⟩, hm⟩ := inside
  obtain ⟨fa, va⟩ := field_valid ha hr
  obtain ⟨fb, vb⟩ := field_valid hb hr
  have hj : k - r.span.start < r.span.length := by unfold Span.stop at hi; omega
  have eq := h i x _ _ va vb (k - r.span.start) (by rw [slice_size _ fa]; exact hj) hm
  rwa [slice_get _ fa hj, slice_get _ fb hj, Nat.add_sub_of_le lo] at eq

end Silmaril.Proofs.Prelude.LayoutRep
