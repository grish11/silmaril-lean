module

public import Silmaril.SSA.IndexedParallel.Coherence
public import Silmaril.SSA.IndexedParallel.Renaming

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

variable {l : Nat} {d : Fin l → Nat}

/-- Rebuild packed blocks from the original slots, then enter a grouped continuation.
Only variable reads and structural constructors are used to build the blocks. -/
def groupBody (β : BoundCtx τ n) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B) :
    Expr P Γ (scope β X).2 B :=
  let Y i := result (block X p i)
  let packRow i := serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  (serial Y packRow).let₁ (rename ((outer β X).up (result Y)) (unpack β Y b))

end Silmaril.SSA.IndexedParallel
