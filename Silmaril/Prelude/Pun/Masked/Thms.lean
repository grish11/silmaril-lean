module

public import Silmaril.Prelude.Pun.Thms
public import Silmaril.Prelude.LayoutRep.Thms
import Silmaril.Proofs.Prelude.Pun.Masked.Images

/-! # Executable criteria when a representative fixes the marked bytes -/

@[expose] public section
namespace Silmaril.Pun
open Silmaril.Pun LayoutRep Model
variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable {f : S → ByteArray} {e : T → ByteArray}
variable {wf : ∀ x, (f x).size = (gs x).size} {we : ∀ y, (e y).size = (gt y).size}
variable {m : S → Nat → Bool} {n : T → Nat → Bool} {x : S} {y : T}

theorem ofBytes_iff : Pun (ofBytes gs f wf) (ofBytes gt e we) x y ↔ f x = e y :=
  ⟨fun ⟨_, a, b⟩ => a.symm.trans b, fun h => ⟨f x, rfl, h⟩⟩

instance : Decidable (Pun (ofBytes gs f wf) (ofBytes gt e we) x y) :=
  decidable_of_iff _ ofBytes_iff.symm

/-- Injective encodings establish uniqueness, but their ranges can be disjoint. -/
theorem partialInjection_ofBytes (hf : Function.Injective f) (he : Function.Injective e) :
    PartialInjection (Pun (ofBytes gs f wf) (ofBytes gt e we)) where
  functional a b := he ((ofBytes_iff.mp a).symm.trans (ofBytes_iff.mp b))
  injective a b := hf ((ofBytes_iff.mp a).trans (ofBytes_iff.mp b).symm)

/-- Compare just the intersection. The target can supply arbitrary source padding. -/
theorem ofMasked_iff :
    Pun (ofMasked gs f wf m) (ofMasked gt e we n) x y ↔
      (f x).size = (e y).size ∧ Agree (fun i => m x i && n y i) (f x) (e y) :=
  Proofs.Prelude.Pun.Masked.ofMasked_iff

instance : Decidable (Pun (ofMasked gs f wf m) (ofMasked gt e we n) x y) := by
  refine @decidable_of_iff _ _ ofMasked_iff.symm ?_
  unfold Agree
  infer_instance

theorem clear_congr {mask : Nat → Bool} {a b : ByteArray}
    (sz : a.size = b.size) (h : Agree mask a b) : clear mask a = clear mask b :=
  Proofs.Prelude.Pun.Masked.clear_congr sz h

/-- All source witnesses yield the same cleared bytes. Target validity is still required. -/
theorem zeroizing_ofMasked_iff {t : Model T gt} :
    Zeroizing (ofMasked gs f wf m) t x y ↔ t.valid y (clear (m x) (f x)) :=
  ⟨fun ⟨_, hs, ht⟩ => clear_congr (hs.1.trans (wf x).symm) hs.2 ▸ ht,
    fun ht => ⟨f x, ⟨wf x, fun _ _ _ => rfl⟩, ht⟩⟩

instance : Decidable (Zeroizing (ofMasked gs f wf m) (ofMasked gt e we n) x y) := by
  refine @decidable_of_iff _ _ zeroizing_ofMasked_iff.symm ?_
  unfold ofMasked Agree
  infer_instance

variable {s : Model S gs} {t : Model T gt}
instance [Decidable (Pun s t x y)] : Decidable (Compatible s t x y) := by
  unfold Compatible
  infer_instance

instance [Decidable (Pun s t x y)] : Decidable (Conservative s t x y) := by
  unfold Conservative
  infer_instance

end Silmaril.Pun
