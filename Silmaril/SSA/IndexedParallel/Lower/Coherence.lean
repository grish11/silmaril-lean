module

public import Silmaril.SSA.IndexedParallel.Lower.Layout
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Layout
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Coherence

/-! # When changes of order and grouping preserve parallel computations -/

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
open Parallel.Institution (Model observation)

variable {l : Nat} {d : Fin l → Nat}

theorem map_groupBody (σ : P ⟶ Q) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B) :
    (groupBody β X p b).map σ = groupBody β X p (b.map σ) :=
  Proofs.map_groupBody σ X p b

section Pairing

variable (D : τ → Type v) [ProductModel D] [UnitModel D]
  {m : Type v → Type v} [Monad m] [LawfulMonad m] (F : Elgot.ParallelPairing m)

/-- A natural pairing allows decoding at each node instead of only at the root. -/
theorem fork_fields (X : Fin k → τ) (a : ∀ i, m (D (X i))) :
    fields D X <$> fork D F.pair X a = IndexedParallel.fork F (fun i => D (X i)) a :=
  Proofs.fork_fields D F X a

theorem fork_permute (X : Fin k → τ) (p : Fin l ≃ Fin k) (a : ∀ i, m (D (X i))) :
    permute D X p <$> fork D F.pair X a = fork D F.pair (X ∘ p) (fun i => a (p i)) :=
  Proofs.fork_permute D F X p a

theorem fork_regroup (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k) (a : ∀ i, m (D (X i))) :
    regroup D X p <$> fork D F.pair X a =
      fork D F.pair (fun i => result (block X p i))
        (fun i => fork D F.pair (block X p i) (fun j => a (p ⟨i, j⟩))) :=
  Proofs.fork_regroup D F X p a

end Pairing

variable {D : τ → Type v} [ProductModel D] [UnitModel D] (ht : t ≠ .iter) (L : Control t D Id)

/-- Converting the scope of a body has no effect on the already computed fields. -/
theorem eval_groupBody (M : Model D P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (x : D (result X)) :
    Expr.eval ht L M (groupBody β X p b) γ (frame D β X (ρ, x)) =
      Expr.eval ht L M b γ (frame D β (fun i => result (block X p i)) (ρ, regroup D X p x)) :=
  Proofs.eval_groupBody ht L M X p b γ ρ x

variable (M : Model D P) (F : Elgot.ParallelPairing M.M)

/-- Moving actual branches also requires a hypothesis on the model's operation. -/
theorem sat_permute (hf : @M.par = @F.pair) (X : Fin k → τ) (e : Branches t P Γ β X)
    (p : Fin l ≃ Fin k) (b : Expr t P Γ (scope β (X ∘ p)).2 B) :
    ((observation ht L Γ).obj P).Sat M
      ((letPar (X ∘ p) (fun i => e (p i)) b).equate (letPar X e (rename (align β X p) b))) :=
  Proofs.sat_permute ht L M F hf X e p b

/-- Blocks can be empty or singletons. The bijection accounts for every original field. -/
theorem sat_regroup (hf : @M.par = @F.pair) (X : Fin k → τ) (e : Branches t P Γ β X)
    (p : (Σ i, Fin (d i)) ≃ Fin k) (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B) :
    ((observation ht L Γ).obj P).Sat M
      ((letPar (fun i => result (block X p i))
        (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩))) b).equate
        (letPar X e (groupBody β X p b))) :=
  Proofs.sat_regroup ht L M F hf X e p b

end Silmaril.SSA.IndexedParallel.Lower
