module

public import Silmaril.SSA.IndexedParallel.Lower.Layout
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Interpret
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Relabel
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Sequential
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Layout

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

namespace Proofs

variable {l : Nat} {d : Fin l → Nat}

theorem map_groupBody (σ : P ⟶ Q) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B) :
    (groupBody β X p b).map σ = groupBody β X p (b.map σ) := by
  let Y i := result (block X p i)
  let row (P : InstrSig τ ε) : Branches t P Γ (scope β X).2 Y :=
    fun i => serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  have h : (serial Y (row P)).map σ = serial Y (row Q) := by
    simp only [row, map_serial, map_field]
  let r := (outer β X).up (result Y)
  exact congrArg₂ Expr.let₁ h ((map_rename σ r _).trans (congrArg (rename r) (map_unpack σ Y b)))

variable {D : τ → Type v} [ProductModel D] [UnitModel D] (ht : t ≠ .iter) (L : Control t D Id)

set_option backward.isDefEq.respectTransparency false in
theorem eval_groupBody (M : Model D P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (x : D (result X)) :
    Expr.eval ht L M (groupBody β X p b) γ (frame D β X (ρ, x)) =
      Expr.eval ht L M b γ (frame D β (fun i => result (block X p i)) (ρ, regroup D X p x)) := by
  let Y i := result (block X p i)
  let ξ := slots D β X (ρ, fields D X x)
  let xs i j := fields D X x (p ⟨i, j⟩)
  let ys i := (fields D (block X p i)).symm (xs i)
  let row : Branches t P Γ (scope β X).2 Y :=
    fun i => serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  have h (i : Fin l) : Expr.eval ht L M (row i) γ ξ = pure (ys i) :=
    eval_serial_pure ht L M _ _ γ ξ (xs i) (fun j => eval_field ht L M X (p ⟨i, j⟩) γ ρ (fields D X x))
  change (Expr.eval ht L M (serial Y row) γ ξ >>= fun y =>
    Expr.eval ht L M (rename ((outer β X).up _) (unpack β Y b)) γ (ξ.snoc y)) = _
  rw [eval_serial_pure ht L M Y row γ ξ ys h, pure_bind, eval_rename,
    pull_up, pull_outer, eval_unpack]
  rfl

variable (M : Model D P) (F : Elgot.ParallelPairing M.M)

theorem sat_permute (hf : @M.par = @F.pair) (X : Fin k → τ) (e : Branches t P Γ β X)
    (p : Fin l ≃ Fin k) (b : Expr t P Γ (scope β (X ∘ p)).2 B) :
    ((observation ht L Γ).obj P).Sat M
      ((letPar (X ∘ p) (fun i => e (p i)) b).equate (letPar X e (rename (align β X p) b))) := by
  intro γ ρ
  change BoundEnv D β at ρ
  change (letPar (X ∘ p) (fun i => e (p i)) b).eval ht L M γ ρ =
    (letPar X e (rename (align β X p) b)).eval ht L M γ ρ
  rw [eval_letPar, eval_letPar, hf, ← fork_permute D F X p (fun i => (e i).eval ht L M γ ρ), bind_map_left]
  apply congrArg (_ >>= ·)
  funext x
  rw [eval_rename]
  change b.eval ht L M γ (slots D β (X ∘ p) (ρ, fields D (X ∘ p) (permute D X p x))) =
    b.eval ht L M γ (pull D (align β X p) (slots D β X (ρ, fields D X x)))
  rw [pull_align, funext (fields_permute D X p x)]

theorem sat_regroup (hf : @M.par = @F.pair) (X : Fin k → τ) (e : Branches t P Γ β X)
    (p : (Σ i, Fin (d i)) ≃ Fin k) (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B) :
    ((observation ht L Γ).obj P).Sat M
      ((letPar (fun i => result (block X p i))
        (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩))) b).equate
        (letPar X e (groupBody β X p b))) := by
  intro γ ρ
  change BoundEnv D β at ρ
  change (letPar (fun i => result (block X p i))
    (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩))) b).eval ht L M γ ρ =
      (letPar X e (groupBody β X p b)).eval ht L M γ ρ
  simp only [eval_letPar, eval_gather, hf]
  rw [← fork_regroup D F X p (fun i => (e i).eval ht L M γ ρ), bind_map_left]
  apply congrArg (_ >>= ·)
  funext x
  exact (eval_groupBody ht L M X p b γ ρ x).symm

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
