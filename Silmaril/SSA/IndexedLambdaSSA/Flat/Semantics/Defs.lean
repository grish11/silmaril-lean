module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Expansion
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Thms

/-! # Finite jumps and paths of the written flat program -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {l b e n : Nat}
  (instr : Φ → Value α → σ → Value α → σ → Prop)

/-- Use the indexed expression semantics. The ambient environment is read
only at in-scope positions. -/
abbrev Operand.Eval (env : Env α) (a : Operand p Φ n) := Expr.Eval instr env a.erase

/-- One jump from a flat tree. Only the selected arm executes. No synthetic
label or temporary occurs in the written rules. -/
inductive Flat.Step : {n : Nat} → Env α → Flat p Φ l n → σ → Fin l → Value α → σ → Prop
  | br {n env s t v i} {a : Operand p Φ n} :
      Operand.Eval instr env a s v t → Step env (.br i a) s i v t
  | let₁ {n env s m t v x i r} {a : Operand p Φ n} :
      Operand.Eval instr env a s x m → Step (extend env x) r m i v t →
      Step env (.let₁ a r) s i v t
  | split {n env s m t v x y i r h} {a : Operand p Φ n} :
      Operand.Eval instr env a s (.pair x y) m → Step (extend (extend env x) y) r m i v t →
      Step env (.split h a r) s i v t
  | switch {n k env s m t v x i r} {h : Spelling p k} {a : Operand p Φ n} (j : Fin k) :
      Operand.Eval instr env a s (variant j x) m → Step (extend env x) (r j) m i v t →
      Step env (.switch h a r) s i v t

/-- Follow internal edges. Each block sees the original captures extended by
the new payload, and receives the state from the previous jump. -/
inductive FiniteCFG.Path (env : Env α) (g : FiniteCFG p Φ b e n) :
    Fin (b + e) → Value α → σ → Fin e → Value α → σ → Prop
  | exit (i : Fin e) (x : Value α) (s : σ) : Path env g (i.natAdd b) x s i x s
  | step (j : Fin b) {x y v s m t next i} :
      Flat.Step instr (extend env x) (g.block j) s next y m →
      Path env g next y m i v t → Path env g (j.castAdd e) x s i v t

def FiniteCFG.Eval (env : Env α) (g : FiniteCFG p Φ b e n)
    (s : σ) (i : Fin e) (v : Value α) (t : σ) : Prop :=
  ∃ j x m, Flat.Step instr env g.entry s j x m ∧ FiniteCFG.Path instr env g j x m i v t

end Silmaril.SSA.IndexedLambdaSSA
