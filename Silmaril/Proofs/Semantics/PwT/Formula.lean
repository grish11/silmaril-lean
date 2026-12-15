module

public import Silmaril.Semantics.PwT.Formula.Defs

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics.PwT

variable (w : World) (p b : Formula)

@[local simp] theorem holds_ff : ¬ Formula.ff.Holds w := by simp [Formula.Holds, Formula.eval]

@[local simp] theorem holds_tt : Formula.tt.Holds w := rfl

@[local simp] theorem holds_neg : p.neg.Holds w ↔ ¬ p.Holds w := by
  simp [Formula.Holds, Formula.eval]

@[local simp] theorem holds_disj : (p.disj b).Holds w ↔ p.Holds w ∨ b.Holds w := by
  simp [Formula.Holds, Formula.eval]

@[local simp] theorem holds_conj : (p.conj b).Holds w ↔ p.Holds w ∧ b.Holds w := by
  simp [Formula.conj]

@[local simp] theorem holds_impl : (p.impl b).Holds w ↔ (p.Holds w → b.Holds w) := by
  simp only [Formula.impl, holds_disj, holds_neg]
  grind

@[local simp] theorem holds_conjList (ps : List Formula) :
    (Formula.conjList ps).Holds w ↔ ∀ a ∈ ps, a.Holds w := by
  induction ps with
  | nil => simp [Formula.conjList]
  | cons a ps ih =>
    change (a.conj (Formula.conjList ps)).Holds w ↔ _
    simp [ih]

@[local simp] theorem holds_disjList (ps : List Formula) :
    (Formula.disjList ps).Holds w ↔ ∃ a ∈ ps, a.Holds w := by
  induction ps with
  | nil => simp [Formula.disjList]
  | cons a ps ih =>
    change (a.disj (Formula.disjList ps)).Holds w ↔ _
    simp [ih]

theorem equiv_iff_entails : p.Equiv b ↔ p.Entails b ∧ b.Entails p :=
  ⟨fun h => ⟨fun w => (h w).mp, fun w => (h w).mpr⟩,
   fun h w => ⟨h.1 w, h.2 w⟩⟩

theorem satisfiable_iff : p.Satisfiable ↔ ¬ p.Entails .ff := by
  simp [Formula.Satisfiable, Formula.Entails]

@[local simp] theorem expr_eval_substReg (n m : Expr) (r : Reg) :
    (n.substReg r m).eval w = n.eval (w.setReg r (m.eval w)) := by
  cases n with
  | reg y => by_cases h : r = y <;> simp [Expr.substReg, Expr.eval, World.setReg, h]
  | _ => rfl

@[local simp] theorem expr_eval_substEReg (n m : Expr) (e : Event) :
    (n.substEReg e m).eval w = n.eval (w.setEReg e (m.eval w)) := by
  cases n with
  | ereg y => by_cases h : e = y <;> simp [Expr.substEReg, Expr.eval, World.setEReg, h]
  | _ => rfl

@[local simp] theorem eval_substReg (r : Reg) (m : Expr) :
    (p.substReg r m).eval w = p.eval (w.setReg r (m.eval w)) := by
  unfold Formula.substReg
  induction p <;> simp [Formula.mapExpr, Formula.eval, *] <;> rfl

@[local simp] theorem eval_substERegVal (e : Event) (v : Value) :
    (p.substERegVal e v).eval w = p.eval (w.setEReg e v) := by
  unfold Formula.substERegVal
  induction p <;> simp [Formula.mapExpr, Formula.eval, *] <;> rfl

@[local simp] theorem eval_substLoc (x : Loc) (m : Expr) :
    (p.substLoc x m).eval w = p.eval (w.setLoc x (m.eval w)) := by
  have he (n : Expr) : n.eval (w.setLoc x (m.eval w)) = n.eval w := by cases n <;> rfl
  induction p with
  | eqLE y n =>
    simp only [Formula.eval, he]
    by_cases h : x = y <;> simp [Formula.substLoc, Formula.eval, h, World.setLoc]
  | _ => simp [Formula.substLoc, Formula.eval, *] <;> rfl

@[local simp] theorem eval_substQ (x : Loc) :
    (p.substQ x b).eval w = p.eval (w.setQ x (b.eval w)) := by
  have he (n : Expr) : n.eval (w.setQ x (b.eval w)) = n.eval w := by cases n <;> rfl
  induction p with
  | q y => by_cases h : x = y <;> simp [Formula.substQ, Formula.eval, h, World.setQ]
  | _ => simp [Formula.substQ, Formula.eval, *] <;> rfl

end Silmaril.Proofs.Semantics.PwT
