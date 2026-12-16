module

public import Silmaril.SSA.IndexedParallel.Defs

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

/-- A reference to an existing slot of the required type. -/
abbrev Ref (β : BoundCtx τ n) (A : τ) := {i : Fin n // β.get i = A}

variable {m l : Nat} {δ : BoundCtx τ m}

/-- Locate the ambient slots below all newly bound fields. -/
def outer : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    BoundCtx.Renaming β (scope β X).2
  | _, 0, β, _ => .id β
  | _, _+1, β, X => (BoundCtx.Renaming.succ β (X 0)).comp (outer (.snoc β (X 0)) (Fin.tail X))

/-- Locate a branch by its original index despite newest-first variable lookup. -/
def fieldRef : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    (i : Fin k) → Ref (scope β X).2 (X i)
  | _, 0, _, _, i => i.elim0
  | _, _+1, β, X, i =>
    let r := outer (.snoc β (X 0)) (Fin.tail X)
    Fin.cases ⟨r.toFun 0, r.typed 0⟩ (fieldRef (.snoc β (X 0)) (Fin.tail X)) i

/-- Access a field inside a continuation by its branch index. -/
def field (β : BoundCtx τ n) (X : Fin k → τ) (i : Fin k) : Expr P Γ (scope β X).2 (X i) :=
  let j := fieldRef β X i
  Expr.cast j.2 ⟨.bv j.1, .bv⟩

def snocRef (r : BoundCtx.Renaming β δ) (j : Ref δ A) : BoundCtx.Renaming (.snoc β A) δ :=
  ⟨Fin.cons j.1 r.toFun, Fin.cases j.2 r.typed⟩

/-- Supply a typed target slot for each additional branch slot. -/
def withRefs : {n k : Nat} → {β : BoundCtx τ n} → BoundCtx.Renaming β δ →
    (X : Fin k → τ) → ((i : Fin k) → Ref δ (X i)) → BoundCtx.Renaming (scope β X).2 δ
  | _, 0, _, r, _, _ => r
  | _, _+1, _, r, X, f => withRefs (snocRef r (f 0)) (Fin.tail X) (Fin.tail f)

/-- Move a body in reordered scope back to the original field order. -/
def align (β : BoundCtx τ n) (X : Fin k → τ) (p : Fin l ≃ Fin k) :
    BoundCtx.Renaming (scope β (X ∘ p)).2 (scope β X).2 :=
  withRefs (outer β X) (X ∘ p) (fun i => fieldRef β X (p i))

/-- Rebuild a packed *value* from existing slots and run the packed body.
The weakened ambient slots still refer to the original environment. -/
def pack (β : BoundCtx τ n) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B) :
    Expr P Γ (scope β X).2 B :=
  (serial X (field β X)).let₁ (rename ((outer β X).up (result X)) b)

end Silmaril.SSA.IndexedParallel
