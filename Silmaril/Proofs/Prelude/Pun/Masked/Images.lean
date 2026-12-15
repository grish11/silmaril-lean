module

public import Silmaril.Prelude.Pun.Thms
public import Silmaril.Prelude.LayoutRep.Thms

public section
namespace Silmaril.Proofs.Prelude.Pun.Masked
open Silmaril.Pun LayoutRep Model
variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable {f : S → ByteArray} {e : T → ByteArray}
variable {wf : ∀ x, (f x).size = (gs x).size} {we : ∀ y, (e y).size = (gt y).size}
variable {m : S → Nat → Bool} {n : T → Nat → Bool} {x : S} {y : T}

theorem ofMasked_iff :
    Pun (ofMasked gs f wf m) (ofMasked gt e we n) x y ↔
      (f x).size = (e y).size ∧ Agree (fun i => m x i && n y i) (f x) (e y) := by
  constructor
  · rintro ⟨b, ⟨hs, as⟩, ht, atgt⟩
    refine ⟨(wf x).trans (hs.symm.trans (ht.trans (we y).symm)), fun i hi h => ?_⟩
    have hb : i < b.size := hs.symm ▸ wf x ▸ hi
    obtain ⟨hm, hn⟩ := Bool.and_eq_true_iff.mp h
    exact (as i hb hm).symm.trans (atgt i hb hn)
  · rintro ⟨sz, agree⟩
    let pad := fun i : Nat => ((e y).data[i]?).getD 0
    let b := fill (m x) pad (f x)
    have hs : (ofMasked gs f wf m).valid x (f x) := ⟨wf x, fun _ _ _ => rfl⟩
    refine ⟨b, fill_valid pad hs, (fill_size _ _ _).trans (sz.trans (we y)), ?_⟩
    intro i hi hn
    have hf : i < (f x).size := (fill_size (m x) pad (f x)) ▸ hi
    rw [show b = fill (m x) pad (f x) from rfl, fill_at _ _ _ hf]
    split
    · rename_i hm
      exact agree i hf (Bool.and_eq_true_iff.mpr ⟨hm, hn⟩)
    · simp [pad, show i < (e y).size from sz ▸ hf]

theorem clear_congr {mask : Nat → Bool} {a b : ByteArray}
    (sz : a.size = b.size) (h : Agree mask a b) : clear mask a = clear mask b := by
  apply agree_all (by simp [sz])
  intro i hi _
  rw [clear_size] at hi
  rw [clear, clear, fill_at _ _ a hi, fill_at _ _ b (sz ▸ hi)]
  split
  · exact h i hi (by assumption)
  · rfl

end Silmaril.Proofs.Prelude.Pun.Masked
