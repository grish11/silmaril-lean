module

public import Silmaril.SSA.Isotope.LetParIter.Categorical.Agreement.Defs
import Silmaril.Semantics.Categories.Freyd.Parallel.Thms

/-! Mixed extension of the native exact Kleisli agreement proof. -/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.dsimp.instances true

namespace Silmaril.Isotope.LetParIter.Categorical.Proofs

open CategoryTheory CategoryTheory.Limits Silmaril.Elgot
open Silmaril.Isotope.Semantics
open Parallel (Derivation)
open LetIter.Semantics.Categorical
  (ofTypeModel ofInstructionModel ctxObj boundObj freeEnv boundEnv boundEnv_snoc)
open LetIter.ProofRelevant.Semantics.Categorical
  (bind_of pair_of caseWithContext_of contextualLoop_of typeJ)

universe u v w q

variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
  [Iterate m] [LawfulElgotMonad m] [∀ X Y : Kleisli (ofTypeMonad m), Preorder (X ⟶ Y)]

local notation "K" => Kleisli.Adjunction.toKleisli (ofTypeMonad m)

omit [Iterate m] [LawfulElgotMonad m] in
theorem par_at (P : FreydCategory.OrderedParallel K) {R A B : Type v}
    (f : (K).obj R ⟶ (K).obj A) (g : (K).obj R ⟶ (K).obj B) (r : R) :
    (P.par f g).of r = productOfType P (f.of r) (g.of r) := by
  let k : PUnit ⟶ R := TypeCat.ofHom fun _ => r
  have h := P.par_reindex k f g
  have reindex {X : Type v} (t : (K).obj R ⟶ (K).obj X) :
      (K).map k ≫ t = Kleisli.Hom.mk (TypeCat.ofHom fun _ => t.of r) := by
    ext x
    simp [k, joinM]
  rw [reindex f, reindex g, reindex (P.par f g)] at h
  exact congrArg (fun t => t.of PUnit.unit) h
private def constant {A : Type v} (x : m A) : (K).obj PUnit ⟶ (K).obj A :=
  Kleisli.Hom.mk (TypeCat.ofHom fun _ => x)

omit [Iterate m] [LawfulElgotMonad m] [∀ X Y : Kleisli (ofTypeMonad m), Preorder (X ⟶ Y)] in
private theorem post {A B : Type v} (f : (K).obj PUnit ⟶ (K).obj A) (g : A ⟶ B) :
    (f ≫ (K).map g).of PUnit.unit = _root_.Functor.map (f := m) (fun a => g a) (f.of PUnit.unit) := by
  simp [joinM]

@[expose] noncomputable def pairing (P : FreydCategory.OrderedParallel K) : ParallelPairing m where
  pair := productOfType P
  natural f g x y := by
    have h := P.par_postmap (constant x) (constant y) (TypeCat.ofHom f) (TypeCat.ofHom g)
    have e := congrArg (fun t => t.of PUnit.unit) h
    simp only [post, par_at] at e
    exact e
  swap x y := by
    have h := P.par_swap (constant x) (constant y)
    have e := congrArg (fun t => t.of PUnit.unit) h
    simp only [post, par_at] at e
    exact e
  assoc x y z := by
    have h := P.par_assoc (constant x) (constant y) (constant z)
    have e := congrArg (fun t => t.of PUnit.unit) h
    simp only [post, par_at] at e
    exact e
  rightUnit x := by
    have h := P.par_unit_right (constant x)
    have e := congrArg (fun t => t.of PUnit.unit) h
    simp only [post, par_at] at e
    exact e


variable {τ : Type u} [TypeFormers τ] (D : τ → Type v)
  [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]
  {ν : Type w} [DecidableEq ν] {Φ : Type q} [HasTy Φ τ]
  (M : Isotope.Semantics.InstructionModel D Φ m)

theorem denoteOfType_eq (P : FreydCategory.OrderedParallel K) {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} {A : τ} (h : Derivation Φ Γ β t A)
    (γ : ctxObj (ofTypeModel D) Γ) (ρ : boundObj (ofTypeModel D) β) :
    (denoteOfType D M P h).of (γ, ρ) =
      Derivation.denote D M (productOfType P) (iterControl D m) h (freeEnv D γ) (boundEnv D ρ) := by
  induction h with
  | fv _ => rfl
  | bv => rfl
  | @op n β a f ha ih =>
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofInstructionModel, ofTypeModel, joinM,
        bind_map_left]
      exact congrArg (fun x => x >>= M.eval f) (ih ρ)
  | let₁ ha hb iha ihb =>
      have hia := iha ρ
      simp only [denoteOfType, ofTypeModel] at hia
      have hib (a) := ihb (ρ, a)
      simp only [boundEnv_snoc] at hib
      simp only [denoteOfType, ofTypeModel] at hib
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel]
      refine (bind_of (m := m) _ _ (γ, ρ)).trans ?_
      simp only [Bind.kleisliRight]
      refine congrArg₂ (fun x k => x >>= k) hia ?_
      funext a
      simp [joinM]
      exact hib a
  | unit => rfl
  | pair ha hb iha ihb =>
      have hp := pair_of (m := m) (denoteOfType D M P ha) (denoteOfType D M P hb) (γ, ρ)
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl, ofTypeModel, joinM]
      refine (congrArg
        (fun x => Functor.map (f := m) (ProductModel.productEquiv (D := D) _ _).symm x) hp).trans ?_
      simp only [Bind.kleisliRight, map_bind, bind_pure_comp, Functor.map_map, iha ρ, ihb ρ]
      rfl
  | @let₂ n β a A B c C ha hc iha ihc =>
      have hia := iha ρ
      simp only [denoteOfType, ofTypeModel] at hia
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel]
      refine (bind_of (m := m) _ _ (γ, ρ)).trans ?_
      simp only [Bind.kleisliRight]
      refine congrArg₂ (fun x k => x >>= k) hia ?_
      funext ab
      simp [joinM]
      change (denoteOfType D M P hc).of
        (γ, ((ρ, (ProductModel.productEquiv (D := D) A B ab).1),
          (ProductModel.productEquiv (D := D) A B ab).2)) = _
      have h := ihc ((ρ, (ProductModel.productEquiv (D := D) A B ab).1),
        (ProductModel.productEquiv (D := D) A B ab).2)
      rw [boundEnv_snoc D (β := .snoc β A), boundEnv_snoc D (β := β)] at h
      exact h
  | inl ha ih =>
      have hi := ih ρ
      simp only [denoteOfType, ofTypeModel] at hi
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel, joinM, bind_map_left]
      exact hi
  | inr hb ih =>
      have hi := ih ρ
      simp only [denoteOfType, ofTypeModel] at hi
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel, joinM, bind_map_left]
      exact hi
  | case he hl hr ihe ihl ihr =>
      have hie := ihe ρ
      simp only [denoteOfType, ofTypeModel] at hie
      have hil (a) := ihl (ρ, a)
      simp only [boundEnv_snoc] at hil
      simp only [denoteOfType, ofTypeModel] at hil
      have hir (b) := ihr (ρ, b)
      simp only [boundEnv_snoc] at hir
      simp only [denoteOfType, ofTypeModel] at hir
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel]
      refine (caseWithContext_of (m := m) _ _ _ (γ, ρ)).trans ?_
      simp [Bind.kleisliRight, joinM]
      refine congrArg₂ (fun x k => x >>= k) ?_ ?_
      · exact hie
      funext e
      dsimp only [Kleisli.Adjunction.toKleisli] at hil hir ⊢
      cases h : CoproductModel.coprodEquiv (D := D) _ _ e with
      | inl a =>
          exact hil a
      | inr b =>
          exact hir b
  | abort ha ih =>
      have hi := ih ρ
      simp only [denoteOfType, ofTypeModel] at hi
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel,
        joinM, bind_map_left]
      refine congrArg₂ (fun x k => x >>= k) hi ?_
      funext z
      exact PEmpty.elim (EmptyModel.emptyEquiv (D := D) z)
  | iter ha hb iha ihb =>
      have hia := iha ρ
      simp only [denoteOfType, ofTypeModel] at hia
      have hib (a) := ihb (ρ, a)
      simp only [boundEnv_snoc] at hib
      simp only [denoteOfType, ofTypeModel] at hib
      simp [denoteOfType, Categorical.denote, Derivation.denote, iterControl,
        ofTypeModel]
      refine (bind_of (m := m) _ _ (γ, ρ)).trans ?_
      simp only [Bind.kleisliRight]
      refine congrArg₂ (fun x k => x >>= k) hia ?_
      funext a
      simp []
      refine (contextualLoop_of (m := m) _ (γ, ρ) a).trans ?_
      apply congrArg (fun q => Silmaril.Elgot.iter (m := m) q a)
      funext x
      dsimp only [typeJ, Kleisli.Adjunction.toKleisli, ofTypeMonad, ofTypeFunctor] at hib ⊢
      simp [Bind.kleisliRight, joinM]
      exact hib x
  | par ha hb iha ihb =>
      have hp := par_at P (denoteOfType D M P ha) (denoteOfType D M P hb) (γ, ρ)
      simp [denoteOfType, Categorical.denote, Derivation.denote, ofTypeModel, joinM]
      rw [iha ρ, ihb ρ] at hp
      exact congrArg (fun x => (ProductModel.productEquiv (D := D) _ _).symm <$> x) hp

end Silmaril.Isotope.LetParIter.Categorical.Proofs
