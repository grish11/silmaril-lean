module

public import Silmaril.Semantics.Pomset.Substitution.Defs
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.EquivFin

public section

namespace Silmaril.Proofs.Semantics.Pomset.Substitution

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w
variable {A : Type v} {B : Type w}

private theorem finite_sigma_iff {I : Type u} (X : I → Type u) :
    Finite (Σ i, X i) ↔ (∀ i, Finite (X i)) ∧ Finite {i // Nonempty (X i)} := by
  constructor
  · intro h
    refine ⟨fun i => Finite.of_injective (fun x => (⟨i, x⟩ : Σ i, X i)) ?_, ?_⟩
    · intro x y heq
      cases heq
      rfl
    · apply Finite.of_surjective (fun p : Σ i, X i => (⟨p.1, ⟨p.2⟩⟩ : {i // Nonempty (X i)}))
      rintro ⟨i, ⟨x⟩⟩
      exact ⟨⟨i, x⟩, rfl⟩
  · rintro ⟨blocks, indices⟩
    apply Finite.of_surjective (fun p : Σ i : {i // Nonempty (X i)}, X i.val =>
      (⟨p.1.val, p.2⟩ : Σ i, X i))
    rintro ⟨i, x⟩
    exact ⟨⟨⟨i, ⟨x⟩⟩, x⟩, rfl⟩

theorem finite_bind_iff (P : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Finite (P.bind f).E ↔ (∀ e, Finite (f (P.label e)).E) ∧
      Finite {e // Nonempty (f (P.label e)).E} :=
  finite_sigma_iff (fun e => (f (P.label e)).E)

theorem finite_bind (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    [Finite P.E] (fin : ∀ e, Finite (f (P.label e)).E) : Finite (P.bind f).E := by
  exact inferInstanceAs (Finite (Σ e : P.E, (f (P.label e)).E))

theorem finite_stable (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    (fin : ∀ e, Finite (f (P.label e)).E) (live : ∀ e, Nonempty (f (P.label e)).E) :
    Finite P.E ↔ Finite (P.bind f).E := by
  constructor
  · intro h
    exact finite_bind P f fin
  · intro h
    apply Finite.of_surjective (fun x : (P.bind f).E => x.1)
    intro e
    obtain ⟨x⟩ := live e
    exact ⟨⟨e, x⟩, rfl⟩

variable (P : Pomset.{u} A) (f : A → Pomset.{u} B)

/-- The past of (e, x) consists of predecessor blocks in their entirety, together
with the strict past of x inside its own block. -/
private theorem finite_below (e : P.E) (x : (f (P.label e)).E) :
    Finite ((P.bind f).below ⟨e, x⟩) ↔
      Finite (Σ i : P.below e, (f (P.label i.val)).E) ∧ Finite ((f (P.label e)).below x) := by
  let outer : (Σ i : P.below e, (f (P.label i.val)).E) → (P.bind f).below ⟨e, x⟩ :=
    fun p => ⟨⟨p.1.val, p.2⟩, Or.inl p.1.property⟩
  let inner : (f (P.label e)).below x → (P.bind f).below ⟨e, x⟩ :=
    fun y => ⟨⟨e, y.val⟩, Or.inr ⟨rfl, y.property⟩⟩
  constructor
  · intro h
    constructor
    · apply Finite.of_injective outer
      rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
      cases congrArg Subtype.val h
      rfl
    · apply Finite.of_injective inner
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      cases congrArg Subtype.val h
      rfl
  · rintro ⟨ho, hi⟩
    apply Finite.of_surjective (Sum.elim outer inner)
    rintro ⟨⟨i, y⟩, h | ⟨rfl, h⟩⟩
    · exact ⟨.inl ⟨⟨i, h⟩, y⟩, rfl⟩
    · exact ⟨.inr ⟨y, h⟩, rfl⟩

theorem finiteHeight_bind_iff :
    (P.bind f).FiniteHeight ↔ (∀ e, (f (P.label e)).FiniteHeight) ∧
      ∀ e, Nonempty (f (P.label e)).E → Finite (Σ i : P.below e, (f (P.label i.val)).E) := by
  constructor
  · intro h
    exact ⟨fun e x => ((finite_below P f e x).mp (h ⟨e, x⟩)).2,
      fun e ⟨x⟩ => ((finite_below P f e x).mp (h ⟨e, x⟩)).1⟩
  · rintro ⟨blocks, past⟩ ⟨e, x⟩
    exact (finite_below P f e x).mpr ⟨past e ⟨x⟩, blocks e x⟩

theorem finiteHeight_bind (hP : P.FiniteHeight) (fin : ∀ e, Finite (f (P.label e)).E) :
    (P.bind f).FiniteHeight := by
  apply (finiteHeight_bind_iff P f).mpr
  refine ⟨fun e x => inferInstance, fun e _ => ?_⟩
  have := hP e
  infer_instance

end Silmaril.Proofs.Semantics.Pomset.Substitution
