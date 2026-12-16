module

public import Silmaril.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Eval

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower.Proofs

open CategoryTheory Silmaril.Isotope Semantics
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (Model)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {P : InstrSig τ ε}
  {D : τ → Type v} [ProductModel D] [UnitModel D] {k : Nat}

theorem fork_two {A B : τ} (M : Model D P) (x : M.M (D A)) (y : M.M (D B)) :
    ProductModel.productEquiv (D := D) A B <$>
      fork D M.par (Fin.cons A (fun _ : Fin 1 => B)) (Fin.cons x (fun _ => y)) = M.par x y := by
  let e := ProductModel.productEquiv (D := D) A B
  change e <$> (M.par x y >>= fun v => pure (e.symm v)) = _
  rw [bind_pure_comp, Functor.map_map]
  simp only [e.apply_symm_apply]
  exact id_map _

set_option backward.isDefEq.respectTransparency false in
theorem fork_hom {M N : Model D P} (H : M ⟶ N) (X : Fin k → τ) (a : ∀ i, M.M (D (X i))) :
    H.app (fork D M.par X a) = fork D N.par X (fun i => H.app (a i)) := by
  induction k using Nat.twoStepInduction with
  | zero => exact H.monadHom.map_pure _
  | one => rfl
  | more k _ ih =>
    simp only [fork, H.monadHom.map_bind, H.monadHom.map_pure, H.map_par, ih]
    rfl

variable {ν : Type w} [DecidableEq ν] {t : Tier} [CaseTypes t τ]
  {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A B : τ} {p : Profile}

private theorem expand_ref (j : Ref β A) :
    (Term.cast j.2 (.bv j.1) : Term t p P Γ β A).expand = Expr.cast j.2 ⟨.bv j.1, .bv⟩ := by
  rcases j with ⟨i, rfl⟩
  rfl

theorem expand_slot (X : Fin k → τ) (i : Fin k) :
    (Term.slot (t := t) (p := p) (P := P) (Γ := Γ) β X i).expand = field β X i :=
  expand_ref (fieldRef β X i)

variable (L : Control t D Id) (M : Model D P)

theorem eval_get (s : Spelling p k) (X : Fin k → τ) (i : Fin k) (a : Term t p P Γ β (result X))
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (Term.get s X i a).eval L M γ ρ = (a.eval L M γ ρ >>= fun v => pure (fields D X v i)) := by
  apply congrArg (a.eval L M γ ρ >>= ·)
  funext v
  exact eval_slot L M X i γ ρ (fields D X v)

theorem eval_get_tuple (s r : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : (j : Fin k) → Term t p P Γ β (X j)) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (Term.get s X i (.tuple r X a)).eval L M γ ρ =
      (IndexedProducts.sequence (fun j => (a j).eval L M γ ρ) >>= fun xs => pure (xs i)) := by
  rw [eval_get]
  simp only [Term.eval, bind_map_left, Equiv.apply_symm_apply]

theorem eval_switch_tag (hc : t.HasCase) (s r : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : Term t p P Γ β (X i)) (b : (j : Fin k) → Term t p P Γ (.snoc β (X j)) B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (Term.switch hc s X (.tag hc r X i a) b).eval L M γ ρ = (a.let₁ (b i)).eval L M γ ρ := by
  simp only [Term.eval, bind_assoc, pure_bind]
  apply congrArg (a.eval L M γ ρ >>= ·)
  funext x
  rw [(variants L hc X).apply_symm_apply]

end Silmaril.SSA.IndexedParallel.Lower.Proofs
