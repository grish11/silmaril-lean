module

public import Silmaril.Prelude.Pun.Defs
import Init.Data.ByteArray.Lemmas

/-! # Common images, mask restrictions and writing padding -/

public section
namespace Silmaril.Pun
open LayoutRep

variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable {s : Model S gs} {t : Model T gt} {x : S} {y : T} {a b : ByteArray}

theorem refl (s : Model S gs) (x : S) : Pun s s x x :=
  let ⟨b, h⟩ := s.nonempty x
  ⟨b, h, h⟩

theorem symm (h : Pun s t x y) : Pun t s y x :=
  let ⟨b, hs, ht⟩ := h
  ⟨b, ht, hs⟩

theorem size_eq (h : Pun s t x y) : (gs x).size = (gt y).size :=
  let ⟨_, hs, ht⟩ := h
  (s.size_eq hs).symm.trans (t.size_eq ht)

theorem Conservative.refl (s : Model S gs) (x : S) : Conservative s s x x :=
  ⟨Pun.refl s x, fun _ _ => rfl⟩

theorem Conservative.symm (h : Conservative s t x y) : Conservative t s y x :=
  ⟨h.1.symm, fun i hi => (h.2 i (h.1.size_eq ▸ hi)).symm⟩

theorem Conservative.compatible (h : Conservative s t x y) : Compatible s t x y :=
  ⟨h.1, fun i hi ht => (h.2 i hi).trans ht⟩

theorem conservative_iff :
    Conservative s t x y ↔ Compatible s t x y ∧ Compatible t s y x := by
  refine ⟨fun h => ⟨h.compatible, h.symm.compatible⟩, fun ⟨h, k⟩ => ⟨h.1, ?_⟩⟩
  exact fun i hi => Bool.eq_iff_iff.mpr ⟨k.2 i (h.1.size_eq ▸ hi), h.2 i hi⟩

/-- Any change confined to padding of this source witness retains the target. -/
theorem Compatible.replace (h : Compatible s t x y) (hs : s.valid x a) (ht : t.valid y a)
    (sz : b.size = a.size) (eq : Agree (s.mask x) a b) : t.valid y b :=
  t.padding_irrel ht sz fun i hi hit => eq i hi (h.2 i (s.size_eq hs ▸ hi) hit)

variable (mask : Nat → Bool) (pad : Nat → UInt8)

@[simp] theorem fill_size (a : ByteArray) : (fill mask pad a).size = a.size :=
  Array.size_ofFn

theorem fill_at (a : ByteArray) {i : Nat} (hi : i < a.size) :
    (fill mask pad a).data[i]? = if mask i then a.data[i]? else some (pad i) := by
  cases hm : mask i <;> simp [fill, hi, hm]

theorem agree_fill (a : ByteArray) : Agree mask a (fill mask pad a) :=
  fun i hi hm => by rw [fill_at mask pad a hi, ite_eq_left hm]

theorem fill_valid (h : s.valid x a) : s.valid x (fill (s.mask x) pad a) :=
  s.padding_irrel h (fill_size _ _ _) (agree_fill _ _ _)

@[simp] theorem clear_size (a : ByteArray) : (clear mask a).size = a.size :=
  fill_size _ _ _

theorem clear_valid (h : s.valid x a) : s.valid x (clear (s.mask x) a) :=
  fill_valid _ h

theorem Compatible.zeroizing (h : Compatible s t x y) : Zeroizing s t x y :=
  let ⟨b, hs, ht⟩ := h.1
  ⟨b, hs, h.replace hs ht (clear_size _ b) (agree_fill _ _ b)⟩

theorem Zeroizing.pun (h : Zeroizing s t x y) : Pun s t x y :=
  let ⟨b, hs, ht⟩ := h
  ⟨clear _ b, clear_valid hs, ht⟩

instance [h : AlwaysConservative s t] : AlwaysCompatible s t where
  toTotal := h.toTotal
  compatible p := (h.conservative p).compatible

theorem AlwaysCompatible.zeroizing_iff [h : AlwaysCompatible s t] :
    Zeroizing s t x y ↔ Pun s t x y :=
  ⟨Zeroizing.pun, fun p => (h.compatible p).zeroizing⟩

theorem Injection.unique_target {R : S → T → Prop} [h : Injection R] (x : S) :
    ∃ y, R x y ∧ ∀ z, R x z → z = y :=
  let ⟨y, hy⟩ := h.exists_target x
  ⟨y, hy, fun _ hz => h.functional hz hy⟩

theorem Bijection.unique_source {R : S → T → Prop} [h : Bijection R] (y : T) :
    ∃ x, R x y ∧ ∀ z, R z y → z = x :=
  let ⟨x, hx⟩ := h.surjective y
  ⟨x, hx, fun _ hz => h.injective hz hx⟩

end Silmaril.Pun
