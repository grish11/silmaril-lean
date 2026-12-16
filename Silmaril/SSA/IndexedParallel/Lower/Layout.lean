module

public import Silmaril.SSA.IndexedParallel.Lower.Semantics
public import Silmaril.SSA.IndexedParallel.Coherence

/-! # Layout conversions on computed values -/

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
variable {l : Nat} {d : Fin l → Nat}

/-- Rebuild packed blocks from the original slots, then enter a grouped continuation.
Only variable reads and structural constructors are used to build the blocks. -/
def groupBody (β : BoundCtx τ n) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr t P Γ (scope β (fun i => result (block X p i))).2 B) :
    Expr t P Γ (scope β X).2 B :=
  let Y i := result (block X p i)
  let packRow i := serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  (serial Y packRow).let₁ (rename ((outer β X).up (result Y)) (unpack β Y b))

variable (D : τ → Type v) [ProductModel D] [UnitModel D]

/-- Reindex *results* by pulling fields back along the supplied bijection. -/
def permute (X : Fin k → τ) (p : Fin l ≃ Fin k) :
    D (result X) ≃ D (result (X ∘ p)) :=
  (fields D X).trans ((Equiv.piCongrLeft (fun i => D (X i)) p).symm.trans (fields D (X ∘ p)).symm)

theorem fields_permute (X : Fin k → τ) (p : Fin l ≃ Fin k)
    (a : D (result X)) (i : Fin l) :
    fields D (X ∘ p) (permute D X p a) i = fields D X a (p i) :=
  congrFun ((fields D (X ∘ p)).apply_symm_apply _) i

/-- The outer field is a native product for each block, including empty blocks. -/
def regroup (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k) :
    D (result X) ≃ D (result (fun i => result (block X p i))) :=
  (fields D X).trans ((Equiv.piCongrLeft (fun i => D (X i)) p).symm.trans
    ((Equiv.piCurry (fun i j => D (block X p i j))).trans
      ((Equiv.piCongrRight (fun i => (fields D (block X p i)).symm)).trans (fields D _).symm)))

theorem fields_regroup (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (x : D (result X)) (i : Fin l) (j : Fin (d i)) :
    fields D (block X p i) (fields D (fun i => result (block X p i)) (regroup D X p x) i) j =
      fields D X x (p ⟨i, j⟩) := by
  simp only [regroup, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongrRight_apply, Pi.map_apply]
  rfl

end Silmaril.SSA.IndexedParallel.Lower
