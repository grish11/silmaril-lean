module

public import Silmaril.SSA.FiniteConsequence.Principal.Observation

/-! # A fixed test of a compound computation uses finitely many ideal tests -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence.Principal

open Filter CategoryTheory MonoidalCategory _root_.SSA
open Silmaril.SSA.FiniteConsequence Principal

universe u v
variable {J : Type v} {l : Filter J} {D D' A B C : Type u} {E E' : J → Type u}

private theorem constant (f : Arrow D A) : Observations l f (fun _ => f) :=
  ⟨fun _ => rfl, fun _ => .of_forall fun _ => Iff.rfl⟩

theorem obs_pure (d : ∀ i, D = E i) {v : D ⟶ A} {w : ∀ i, E i ⟶ A} (h : ∀ i, HEq v (w i)) :
    Approximates l (ideals.pure v) (fun i => model.pure (w i)) :=
  ⟨_, constant _, fun i => ideals.pure_heq (d i) rfl (h i)⟩

theorem obs_abort (d : ∀ i, D = E i) :
    Approximates l (ideals.abort (Δ := D) (C := C)) (fun i => model.abort (Δ := E i) (C := C)) :=
  ⟨_, constant _, fun i => ideals.abort_heq (d i) rfl⟩

theorem obs_reidx (d : ∀ i, D = E i) (d' : ∀ i, D' = E' i) {v : D' ⟶ D} {w : ∀ i, E' i ⟶ E i}
    (h : ∀ i, HEq v (w i)) {f : ideals.Hom D A} {F : ∀ i, model.Hom (E i) A}
    (hf : Approximates l f F) :
    Approximates l (ideals.reidx v f) (fun i => model.reidx (w i) (F i)) := by
  obtain ⟨G,g,e⟩ := hf
  refine ⟨fun i => Arrow.reidx v (G i), ⟨?_, fun X => g.sets (v '' X)⟩,
    fun i => ideals.reidx_heq (d' i) (d i) rfl (h i) (e i)⟩
  exact fun i => congrArg (fun r => r ∘ v) (g.returns i)

theorem obs_bind (d : ∀ i, D = E i) {f : ideals.Hom D A} {F : ∀ i, model.Hom (E i) A}
    {g : ideals.Hom (D ⊗ A) B} {G : ∀ i, model.Hom (E i ⊗ A) B}
    (hf : Approximates l f F) (hg : Approximates l g G) :
    Approximates l (ideals.bind f g) (fun i => model.bind (F i) (G i)) := by
  obtain ⟨P,p,e⟩ := hf
  obtain ⟨Q,q,k⟩ := hg
  refine ⟨fun i => (P i).bind (Q i),
    ⟨fun i => congrArg₂ TypeModel.Rel.bind (p.returns i) (q.returns i), ?_⟩,
    fun i => ideals.bind_heq (d i) rfl rfl (e i) (k i)⟩
  intro X
  refine ((p.sets X).and (q.sets (Arrow.graph (Arrow.ret f) X))).mono fun i h => ?_
  change ((P i).small X ∧ (Q i).small (Arrow.graph (P i).ret X)) ↔ _
  rw [p.returns i]
  exact and_congr h.1 h.2

theorem obs_case (d : ∀ i, D = E i)
    {f : ideals.Hom (D ⊗ A) C} {F : ∀ i, model.Hom (E i ⊗ A) C}
    {g : ideals.Hom (D ⊗ B) C} {G : ∀ i, model.Hom (E i ⊗ B) C}
    (hf : Approximates l f F) (hg : Approximates l g G) :
    Approximates l (ideals.case f g) (fun i => model.case (F i) (G i)) := by
  obtain ⟨P,p,e⟩ := hf
  obtain ⟨Q,q,k⟩ := hg
  refine ⟨fun i => (P i).case (Q i),
    ⟨fun i => congrArg₂ TypeModel.Rel.case (p.returns i) (q.returns i), ?_⟩,
    fun i => ideals.case_heq (d i) rfl rfl rfl (e i) (k i)⟩
  exact fun X => ((p.sets (Arrow.left ⁻¹' X)).and (q.sets (Arrow.right ⁻¹' X))).mono
    (fun _ h => and_congr h.1 h.2)

theorem obs_iter (d : ∀ i, D = E i)
    {f : ideals.Hom (D ⊗ A) (B ⊕ₒ A)} {F : ∀ i, model.Hom (E i ⊗ A) (B ⊕ₒ A)}
    (hf : Approximates l f F) :
    Approximates l (ideals.iter f) (fun i => model.iter (F i)) := by
  obtain ⟨P,p,e⟩ := hf
  refine ⟨fun i => (P i).iter, ⟨fun i => congrArg TypeModel.Rel.iter (p.returns i), ?_⟩,
    fun i => ideals.iter_heq (d i) rfl rfl (e i)⟩
  intro X
  refine (p.sets (Arrow.reachable (Arrow.ret f) X)).mono fun i h => ?_
  change (P i).small (Arrow.reachable (P i).ret X) ↔ _
  rw [p.returns i]
  exact h

end Silmaril.Proofs.SSA.FiniteConsequence.Principal
