module

public import Silmaril.SSA.IndexedParallel.Lower.Eval

/-! # Conversion of native continuations between flat and packed contexts -/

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

/-- Access a field inside a continuation by its branch index. -/
def field (β : BoundCtx τ n) (X : Fin k → τ) (i : Fin k) : Expr t P Γ (scope β X).2 (X i) :=
  let j := fieldRef β X i
  Expr.cast j.2 ⟨.bv j.1, .bv⟩

/-- Rebuild a packed *value* from existing slots and run the packed body.
The weakened ambient slots still refer to the original environment. -/
def pack (β : BoundCtx τ n) (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B) :
    Expr t P Γ (scope β X).2 B :=
  (serial X (field β X)).let₁ (rename ((outer β X).up (result X)) b)

end Silmaril.SSA.IndexedParallel.Lower
