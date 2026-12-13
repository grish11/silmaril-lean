module

public import Silmaril.Semantics.PwT.Formula.Defs
import Silmaril.Proofs.Semantics.PwT.Formula

public section

namespace Silmaril.Semantics.PwT

variable (w : World) (p b : Formula)

@[simp] theorem holds_ff : ¬ Formula.ff.Holds w :=
  Proofs.Semantics.PwT.holds_ff w

@[simp] theorem holds_tt : Formula.tt.Holds w :=
  Proofs.Semantics.PwT.holds_tt w

@[simp] theorem holds_neg : p.neg.Holds w ↔ ¬ p.Holds w :=
  Proofs.Semantics.PwT.holds_neg w p

@[simp] theorem holds_disj : (p.disj b).Holds w ↔ p.Holds w ∨ b.Holds w :=
  Proofs.Semantics.PwT.holds_disj w p b

@[simp] theorem holds_conj : (p.conj b).Holds w ↔ p.Holds w ∧ b.Holds w :=
  Proofs.Semantics.PwT.holds_conj w p b

@[simp] theorem holds_impl : (p.impl b).Holds w ↔ (p.Holds w → b.Holds w) :=
  Proofs.Semantics.PwT.holds_impl w p b

@[simp] theorem holds_conjList (ps : List Formula) :
    (Formula.conjList ps).Holds w ↔ ∀ a ∈ ps, a.Holds w :=
  Proofs.Semantics.PwT.holds_conjList w ps

@[simp] theorem holds_disjList (ps : List Formula) :
    (Formula.disjList ps).Holds w ↔ ∃ a ∈ ps, a.Holds w :=
  Proofs.Semantics.PwT.holds_disjList w ps

theorem equiv_iff_entails : p.Equiv b ↔ p.Entails b ∧ b.Entails p :=
  Proofs.Semantics.PwT.equiv_iff_entails p b

theorem satisfiable_iff : p.Satisfiable ↔ ¬ p.Entails .ff :=
  Proofs.Semantics.PwT.satisfiable_iff p

@[simp] theorem expr_eval_substReg (n m : Expr) (r : Reg) :
    (n.substReg r m).eval w = n.eval (w.setReg r (m.eval w)) :=
  Proofs.Semantics.PwT.expr_eval_substReg w n m r

@[simp] theorem expr_eval_substEReg (n m : Expr) (e : Event) :
    (n.substEReg e m).eval w = n.eval (w.setEReg e (m.eval w)) :=
  Proofs.Semantics.PwT.expr_eval_substEReg w n m e

@[simp] theorem eval_substReg (r : Reg) (m : Expr) :
    (p.substReg r m).eval w = p.eval (w.setReg r (m.eval w)) :=
  Proofs.Semantics.PwT.eval_substReg w p r m

@[simp] theorem eval_substERegVal (e : Event) (v : Value) :
    (p.substERegVal e v).eval w = p.eval (w.setEReg e v) :=
  Proofs.Semantics.PwT.eval_substERegVal w p e v

@[simp] theorem eval_substLoc (x : Loc) (m : Expr) :
    (p.substLoc x m).eval w = p.eval (w.setLoc x (m.eval w)) :=
  Proofs.Semantics.PwT.eval_substLoc w p x m

@[simp] theorem eval_substQ (x : Loc) :
    (p.substQ x b).eval w = p.eval (w.setQ x (b.eval w)) :=
  Proofs.Semantics.PwT.eval_substQ w p b x

end Silmaril.Semantics.PwT
