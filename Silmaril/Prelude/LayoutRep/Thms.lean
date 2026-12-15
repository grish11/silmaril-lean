module

public import Silmaril.Prelude.LayoutRep.Defs
import Silmaril.Proofs.Prelude.LayoutRep.Core

/-! # Representation laws and constructors -/

@[expose] public section

namespace Silmaril

universe u v
variable {T : Type u} {U : Type v} {g : T → Layout}

namespace LayoutRep

theorem agree_all {a b : ByteArray} (hs : b.size = a.size)
    (h : Agree (fun _ => true) a b) : a = b :=
  Proofs.Prelude.LayoutRep.agree_all hs h

theorem Selector.size_eq {M : Model T g} (s : Selector M) (x : T) :
    (s.encode x).size = (g x).size := M.size_eq (s.mem x)

namespace Model

variable (M : Model T g)

theorem essential_meaningful {x : T} {i : Nat} (h : M.Essential x i) :
    M.meaningful x i = true :=
  Proofs.Prelude.LayoutRep.essential_meaningful M h

theorem meaningful_iff (h : M.Precise) (x : T) (i : Nat) :
    M.meaningful x i = true ↔ M.Essential x i :=
  ⟨h x i, M.essential_meaningful⟩

theorem essential_of_unique_at {x : T} {i : Nat} (hi : i < (g x).size)
    (unique : ∀ a b, M.valid x a → M.valid x b → a.data[i]? = b.data[i]?) :
    M.Essential x i :=
  Proofs.Prelude.LayoutRep.essential_of_unique_at M hi unique

theorem precise_comap (h : M.Precise) (f : U → T) : (M.comap f).Precise :=
  fun x => h (f x)

theorem noPadding_comap (h : M.NoPadding) (f : U → T) : (M.comap f).NoPadding :=
  ⟨M.precise_comap h.1 f, fun x => h.2 (f x)⟩

variable (g) (f : T → ByteArray) (width : ∀ x, (f x).size = (g x).size)

/-- Exact singleton policy. Use only when the entire byte string is intended
to be significant. In particular, zero-filling a gap does not justify this policy. -/
def ofBytes : Model T g where
  valid x b := b = f x
  mask _ _ := true
  nonempty x := ⟨f x, rfl⟩
  size_eq h := h ▸ width _
  padding_irrel h hs ha := (agree_all hs ha).symm.trans h

instance : Selector (ofBytes g f width) := ⟨f, fun _ => rfl⟩

theorem ofBytes_noPadding : (ofBytes g f width).NoPadding :=
  ⟨fun _ _ h => (ofBytes g f width).essential_of_unique_at
    (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) (fun _ _ ha hb => by rw [ha, hb]),
    fun _ _ _ => rfl⟩

/-- The representative fixes just the marked bytes. Every filling of the
remaining in-range bytes is valid. -/
def ofMasked (mask : T → Nat → Bool) : Model T g where
  valid x b := b.size = (g x).size ∧ Agree (mask x) b (f x)
  mask := mask
  nonempty x := ⟨f x, width x, fun _ _ _ => rfl⟩
  size_eq h := h.1
  padding_irrel h hs ha := ⟨hs.trans h.1, fun i hi hm =>
    (ha i (hs ▸ hi) hm).symm.trans (h.2 i (hs ▸ hi) hm)⟩

instance (mask : T → Nat → Bool) : Selector (ofMasked g f width mask) :=
  ⟨f, fun x => ⟨width x, fun _ _ _ => rfl⟩⟩

theorem ofMasked_precise (mask : T → Nat → Bool) : (ofMasked g f width mask).Precise := by
  intro x i h
  obtain ⟨hi, hm⟩ := Bool.and_eq_true_iff.mp h
  exact (ofMasked g f width mask).essential_of_unique_at (of_decide_eq_true hi) fun _ _ ha hb =>
    (ha.2 i (ha.1.symm ▸ of_decide_eq_true hi) hm).trans (hb.2 i (hb.1.symm ▸ of_decide_eq_true hi) hm).symm

end Model
end LayoutRep

theorem IsPacked.noPadding [HasLayout T] [HasLayoutRep T] [HasPackedLayout T] [IsPacked T] :
    (layoutRep T).NoPadding :=
  Proofs.Prelude.LayoutRep.isPacked_noPadding

@[instance_reducible] def HasPackedLayout.ofDefault [HasLayout T] [HasLayoutRep T]
    (h : (layoutRep T).NoPadding) : HasPackedLayout T :=
  ⟨layoutOf T, layoutRep T, h⟩

instance [HasPackedLayout T] : HasPackedLayout (Packed T) :=
  .ofDefault ((HasPackedLayout.model (T := T)).noPadding_comap HasPackedLayout.noPadding Packed.value)

instance [HasPackedLayout T] : IsPacked (Packed T) := ⟨rfl, fun _ _ => Iff.rfl⟩

end Silmaril
