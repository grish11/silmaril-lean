module

public import Silmaril.Logic.Hoare.Function.Representation

/-! # Entailment and exact round trips for an ABI representation -/

public section

namespace Silmaril.Proofs.Logic.Hoare.Function

open Silmaril.Logic.Hoare.Function

universe a b x y
variable {A : Type a} {B : Type b} {X : Type x} {Y : Type y} (C : Representation A B X Y)

theorem post_iff (p : A → Prop) (q : A → B → Prop) (r : X → Y → Prop) :
    r ≤ C.lowerPost p q ↔ C.Covers p r ∧ ∀ a, p a → C.liftPost r a ≤ q a := by
  constructor
  · intro h
    refine ⟨fun a x y ha e hr => (h x y hr a e ha).1, ?_⟩
    rintro a ha b ⟨x, y, e, hr, d⟩
    exact (h x y hr a e ha).2 b d
  · rintro ⟨cover, image⟩ x y hr a e ha
    exact ⟨cover a x y ha e hr, fun b d => image a ha b ⟨x, y, e, hr, d⟩⟩

theorem pre_roundtrip_iff :
    (∀ p, C.liftPre (C.lowerPre p) = p) ↔ ∀ a, ∃ x, C.Exclusive a x := by
  constructor
  · intro h a
    by_contra no
    have k : C.liftPre (C.lowerPre (· ≠ a)) a := by
      intro x e
      by_contra missing
      apply no
      exact ⟨x, e, fun a' e' => Classical.byContradiction fun ne => missing ⟨a', e', ne⟩⟩
    rw [h] at k
    exact k rfl
  · intro h p
    funext a
    apply propext
    constructor
    · intro k
      obtain ⟨x, e, unique⟩ := h a
      obtain ⟨a', e', yes⟩ := k x e
      exact unique a' e' ▸ yes
    · exact fun ha x e => ⟨a, e, ha⟩

theorem post_roundtrip_iff :
    (∀ q, C.liftPost (C.lowerPost (fun _ => True) q) = q) ↔
      ∀ a b, ∃ x y, C.Isolates a b x y := by
  constructor
  · intro h a b
    let q := fun i j => i = a ∧ j = b
    have k : C.liftPost (C.lowerPost (fun _ => True) q) a b := by rw [h]; exact ⟨rfl, rfl⟩
    obtain ⟨x, y, e, all, d⟩ := k
    refine ⟨x, y, ⟨e, ?_⟩, d, fun b' d' => ((all a e trivial).2 b' d').2⟩
    intro a' e'
    obtain ⟨⟨b', d'⟩, each⟩ := all a' e' trivial
    exact (each b' d').1
  · intro h q
    funext a b
    apply propext
    constructor
    · rintro ⟨x, y, e, all, d⟩
      exact (all a e trivial).2 b d
    · intro yes
      obtain ⟨x, y, ⟨e, unique⟩, d, onlyB⟩ := h a b
      refine ⟨x, y, e, ?_, d⟩
      intro a' e' _
      rw [unique a' e']
      exact ⟨⟨b, d⟩, fun b' d' => (onlyB b' d').symm ▸ yes⟩

end Silmaril.Proofs.Logic.Hoare.Function
