module

public import Silmaril.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Interpret
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Relabel
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Sequential
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Laws
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Eval

/-! # Direct satisfaction, scope conversion and effect-preserving elimination laws -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope Semantics
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (Model observation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} {k n l : Nat} {D : τ → Type v}
  {β : BoundCtx τ n} {δ : BoundCtx τ l} {A B : τ}

theorem pull_outer (X : Fin k → τ) (ρ : BoundEnv D β) (xs : Values D X) :
    pull D (outer β X) (slots D β X (ρ, xs)) = ρ :=
  Proofs.pull_outer X ρ xs

/-- Reordering the *values* in the flat scope leaves the ambient slots intact. -/
theorem pull_align (X : Fin k → τ) (p : Fin l ≃ Fin k) (ρ : BoundEnv D β) (xs : Values D X) :
    pull D (align β X p) (slots D β X (ρ, xs)) =
      slots D β (X ∘ p) (ρ, fun i => xs (p i)) :=
  Proofs.pull_align X p ρ xs

variable [HasProduct τ] [HasUnit τ] {t : Tier} [CaseTypes t τ]
  {ν : Type w} [DecidableEq ν] {Γ : Ctx ν τ} {P Q : InstrSig τ ε} {p : Profile}

theorem map_pack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B) :
    (pack β X b).map σ = pack β X (b.map σ) :=
  Proofs.map_pack σ X b

theorem map_unpack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B) :
    (unpack β X b).map σ = unpack β X (b.map σ) :=
  Proofs.map_unpack σ X b

theorem Term.expand_slot (X : Fin k → τ) (i : Fin k) :
    (slot (t := t) (p := p) (P := P) (Γ := Γ) β X i).expand = field β X i :=
  Proofs.expand_slot X i

variable [ProductModel D] [UnitModel D]

/-- Decode the arity-two result to recover the supplied operation on denoted types. -/
theorem fork_two (M : Model D P) (x : M.M (D A)) (y : M.M (D B)) :
    ProductModel.productEquiv (D := D) A B <$>
      fork D M.par (Fin.cons A (fun _ : Fin 1 => B)) (Fin.cons x (fun _ => y)) = M.par x y :=
  Proofs.fork_two M x y

/-- Strict arrows preserve the finite operation on arbitrary input computations. -/
theorem fork_hom {M N : Model D P} (H : M ⟶ N) (X : Fin k → τ) (a : ∀ i, M.M (D (X i))) :
    H.app (fork D M.par X a) = fork D N.par X (fun i => H.app (a i)) :=
  Proofs.fork_hom H X a

theorem fork_reduct (σ : P ⟶ Q) (M : Model D Q) (X : Fin k → τ) (a : ∀ i, M.M (D (X i))) :
    fork D (M.reduct σ).par X a = fork D M.par X a := rfl

variable (ht : t ≠ .iter) (L : Control t D Id)

section Continuations

variable (M : Model D P)

theorem eval_rename (r : BoundCtx.Renaming β δ) (e : Expr t P Γ β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D δ) :
    (rename r e).eval ht L M γ ρ = e.eval ht L M γ (pull D r ρ) :=
  Proofs.eval_rename ht L M r e γ ρ

theorem eval_unpack (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (v : D (result X)) :
    (unpack β X b).eval ht L M γ (ρ.snoc v) = b.eval ht L M γ (frame D β X (ρ, v)) :=
  Proofs.eval_unpack ht L M X b γ ρ v

theorem eval_pack (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X) :
    (pack β X b).eval ht L M γ (slots D β X (ρ, xs)) = b.eval ht L M γ (ρ.snoc ((fields D X).symm xs)) :=
  Proofs.eval_pack ht L M X b γ ρ xs

theorem sat_unpack_pack (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B) :
    ((observation ht L Γ).obj P).Sat M ((unpack β X (pack β X b)).equate b) :=
  Proofs.sat_unpack_pack ht L M X b

theorem sat_pack_unpack (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B) :
    ((observation ht L Γ).obj P).Sat M ((pack β X (unpack β X b)).equate b) :=
  Proofs.sat_pack_unpack ht L M X b

/-- Native parallel execution followed by one packed let agrees with flat binding. -/
theorem sat_packed (X : Fin k → τ) (e : Branches t P Γ β X) (b : Expr t P Γ (scope β X).2 B) :
    ((observation ht L Γ).obj P).Sat M ((letPar X e b).equate ((gather X e).let₁ (unpack β X b))) :=
  Proofs.sat_packed ht L M X e b

end Continuations

/-- Equality of full monadic computations, including partiality and effects. -/
theorem Term.eval_expand (M : Model D P) (a : Term t p P Γ β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    a.eval L M γ ρ = a.expand.eval ht L M γ ρ :=
  Proofs.eval_expand ht L M a γ ρ

theorem Term.eval_quote (M : Model D P) (e : Expr t P Γ β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (quote ht p e).eval L M γ ρ = e.eval ht L M γ ρ := by
  rw [Term.eval_expand ht, Term.expand_quote]

include ht in
theorem Term.eval_reduct (σ : P ⟶ Q) (M : Model D Q) (a : Term t p P Γ β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (a.map σ).eval L M γ ρ = a.eval L (M.reduct σ) γ ρ := by
  rw [Term.eval_expand ht, expand_reduct, Term.eval_expand ht]

include ht in
theorem Term.eval_hom {M N : Model D P} (f : M ⟶ N) (a : Term t p P Γ β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    f.app (a.eval L M γ ρ) = a.eval L N γ ρ := by
  rw [Term.eval_expand ht, expand_hom, Term.eval_expand ht]

/-- Quotient satisfaction can be checked directly on any two representatives. -/
theorem sat_equate (M : Model D P) (a b : Term t p P Γ β A) :
    ((institution ht L Γ p).obj P).Sat M (a.equate ht b) ↔
      ∀ (γ : FreeEnv D Γ) (ρ : BoundEnv D β), a.eval L M γ ρ = b.eval L M γ ρ := by
  simp only [Term.eval_expand ht]
  exact sat_expand ht L M a b

/-- Test a raw source against a native target even when their expansions differ. -/
theorem validate_iff (M : Model D P) (a : Term t p P Γ β A) (b : Expr t P Γ β A) :
    ((institution ht L Γ p).obj P).Sat M (a.equate ht (Term.quote ht p b)) ↔
      ∀ (γ : FreeEnv D Γ) (ρ : BoundEnv D β), a.eval L M γ ρ = b.eval ht L M γ ρ := by
  simp only [sat_equate, Term.eval_quote]

section Elimination

variable (M : Model D P)

theorem Term.eval_slot (X : Fin k → τ) (i : Fin k)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X) :
    (slot (p := p) β X i).eval L M γ (slots D β X (ρ, xs)) = pure (xs i) :=
  Proofs.eval_slot L M X i γ ρ xs

theorem Term.eval_get (s : Spelling p k) (X : Fin k → τ) (i : Fin k) (a : Term t p P Γ β (result X))
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (get s X i a).eval L M γ ρ = (a.eval L M γ ρ >>= fun v => pure (fields D X v i)) :=
  Proofs.eval_get L M s X i a γ ρ

/-- Projection still sequences every field, including those after the selected index. -/
theorem Term.eval_get_tuple (s r : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : (j : Fin k) → Term t p P Γ β (X j)) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (get s X i (.tuple r X a)).eval L M γ ρ =
      (IndexedProducts.sequence (fun j => (a j).eval L M γ ρ) >>= fun xs => pure (xs i)) :=
  Proofs.eval_get_tuple L M s r X i a γ ρ

/-- Evaluate the payload once, binding it only in the selected arm. -/
theorem sat_switch_tag (hc : t.HasCase) (s r : Spelling p k) (X : Fin k → τ) (i : Fin k)
    (a : Term t p P Γ β (X i)) (b : (j : Fin k) → Term t p P Γ (.snoc β (X j)) B) :
    ((institution ht L Γ p).obj P).Sat M
      ((Term.switch hc s X (.tag hc r X i a) b).equate ht (a.let₁ (b i))) :=
  (sat_equate ht L M _ _).2 (Proofs.eval_switch_tag L M hc s r X i a b)

end Elimination
end Silmaril.SSA.IndexedParallel.Lower
