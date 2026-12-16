module

public import Silmaril.SSA.CalculusInstitution.EquationAction
public import Silmaril.SSA.IndexedProducts.Institution

/-!
# Inlining with a split presentation of terms

An action on the expanded syntax induces a unique action on equations
between classes of raw terms. This is stronger than postcomposing links.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Action

open CategoryTheory Opposite Silmaril.Logic.Institution Silmaril.SSA.IndexedProducts

universe u v j t

variable {Sign : Type u} [Category.{v} Sign] {L : Language.{u, j, t} Sign}
  (Q : Action L) (P : TermPresentation L) {S T : Sign}

/-- Expand, act on the entire equation, then quote into the target classes. -/
def present : Action P.language where
  map f e := (P.equations _).symm (Q.map f (P.equations _ e))
  map_id _ := by rw [Q.map_id, Equiv.symm_apply_apply]
  map_comp _ _ _ := by rw [Equiv.apply_symm_apply, Q.map_comp]

theorem expand_map (f : S ⟶ T) (e : Equation P.language S) :
    P.equations T ((Q.present P).map f e) = Q.map f (P.equations S e) :=
  (P.equations T).apply_symm_apply _

/-- Expansion determines the image uniquely, including its target judgment. -/
theorem map_eq_iff (f : S ⟶ T) (e : Equation P.language S) (e' : Equation P.language T) :
    (Q.present P).map f e = e' ↔ Q.map f (P.equations S e) = P.equations T e' :=
  (P.equations T).symm_apply_eq

/-- Expanding before or after inlining gives identical syntax. -/
theorem expand_inline (p : Sentence P.language S) :
    P.equations S ((Q.present P).inline p) = Q.inline (p.translate (fun X => P.equations X)) :=
  Q.expand_map P p.link p.equation

variable (A : Semantics L)
  (h : ∀ S (p : Sentence L S) M, (A.room S).Sat M p ↔ A.Holds M (Q.inline p))

include h in
theorem sat_present (S : Sign) (p : Sentence P.language S) (M : (A.room S).Mod) :
    ((P.semantics A).room S).Sat M p ↔ (P.semantics A).Holds M ((Q.present P).inline p) := by
  change _ ↔ A.Holds M (P.equations S ((Q.present P).inline p))
  rw [Q.expand_inline]
  exact h S (p.translate (fun X => P.equations X)) M

/-- Sentences are ambient equations on classes, with no source or link. -/
def presented : ClassicInstitution Sign :=
  (Q.present P).classic (P.semantics A) (Q.sat_present P A h)

/-- Expansion gives an isomorphism of the ambient institutions, natural on
every signature map and the identity on entire model categories. -/
def presentedIso :
    (Q.presented P A h).toRoomFunctor ≅ (Q.classic A h).toRoomFunctor :=
  NatIso.ofComponents
    (fun S => roomIso (P.equations S) (Iso.refl (A.models.obj (op S))) (fun _ _ => Iff.rfl))
    (fun f => Room.hom_ext (funext (Q.expand_map P f)) rfl)

theorem entails_presented (Γ : Set (Sentence P.language S)) (p : Sentence P.language S) :
    ((P.semantics A).room S).Entails Γ p ↔
      ((Q.presented P A h).room S).Entails ((Q.present P).inline '' Γ) ((Q.present P).inline p) :=
  (Q.present P).classic_entails_iff (P.semantics A) (Q.sat_present P A h) Γ p

end Silmaril.SSA.CalculusInstitution.Action
