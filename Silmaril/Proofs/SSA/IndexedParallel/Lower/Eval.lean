module

public import Silmaril.SSA.IndexedParallel.Lower.Eval
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Sequential
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Interpret

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]
variable {t : Tier} [CaseTypes t τ] {P Q : InstrSig τ ε} {Γ : Ctx ν τ}
  {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open Semantics
open Parallel (Control)
open Parallel.Institution (Model)

variable {D : τ → Type v} [ProductModel D] [UnitModel D] (ht : t ≠ .iter) (L : Control t D Id)

namespace Proofs
variable {p : Profile}

set_option backward.isDefEq.respectTransparency false in
theorem eval_expand (M : Model D P) (a : Term t p P Γ β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    a.eval L M γ ρ = Expr.eval ht L M a.expand γ ρ := by
  induction a with
  | fv | bv => rfl
  | op _ _ ih =>
    simp only [Term.eval, ih]
    rfl
  | let₁ _ _ ih ik =>
    simp only [Term.eval, ih, ik]
    rfl
  | tuple _ X e ih =>
    simp only [Term.eval, Term.expand, ih]
    exact (eval_serial ht L M X _ γ ρ).symm
  | letTuple _ X a b ih ik =>
    simp only [Term.eval, Term.expand, ih, ik]
    exact (eval_letTuple ht L M X a.expand b.expand γ ρ).symm
  | tag hc _ X i a ih =>
    simp only [Term.eval, Term.expand, ih]
    exact (eval_tag ht L hc M X i a.expand γ ρ).symm
  | switch hc _ X a b ih ik =>
    simp only [Term.eval, Term.expand, ih, ik]
    exact (eval_dispatch ht L hc M X a.expand (fun i => (b i).expand) γ ρ).symm
  | par _ X e ih =>
    simp only [Term.eval, Term.expand, ih]
    exact (eval_gather ht L M X _ γ ρ).symm
  | bindPar _ X e b ih ik =>
    simp only [Term.eval, Term.expand, ih, ik]
    exact (eval_letPar ht L M X _ b.expand γ ρ).symm

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
