module

public import Silmaril.Semantics.PwT.Substitution.Defs
public import Silmaril.Semantics.PwT.Thms
import Silmaril.Proofs.Semantics.PwT.Substitution

public section

namespace Silmaril.Semantics.PwT

/-! ## Expression support and binding (Language.v) -/

universe u v

theorem func_list_cons {α : Type u} {β : Type v} {x : α × β} {xs : List (α × β)}
    (h : Functional (x :: xs)) : Functional xs :=
  Proofs.Semantics.PwT.func_list_cons h

theorem Expr.used_regs_subst_reg (n : Expr) (r : Reg) (m : Expr) (s : Reg) :
    s ∈ (n.substReg r m).usedRegs ↔
      (s ∈ n.usedRegs ∧ s ≠ r) ∨ (r ∈ n.usedRegs ∧ s ∈ m.usedRegs) :=
  Proofs.Semantics.PwT.Expr.used_regs_subst_reg n r m s

theorem Expr.used_eregs_subst_reg (n : Expr) (r : Reg) (m : Expr) (e : Event) :
    e ∈ (n.substReg r m).usedERegs ↔
      e ∈ n.usedERegs ∨ (r ∈ n.usedRegs ∧ e ∈ m.usedERegs) :=
  Proofs.Semantics.PwT.Expr.used_eregs_subst_reg n r m e

theorem Expr.subst_reg_same_reg (n : Expr) (r : Reg) : n.substReg r (.reg r) = n :=
  Proofs.Semantics.PwT.Expr.subst_reg_same_reg n r

theorem Expr.nin_subst_reg (n : Expr) (r : Reg) (m : Expr) (fresh : r ∉ n.usedRegs) :
    n.substReg r m = n :=
  Proofs.Semantics.PwT.Expr.nin_subst_reg n r m fresh

theorem Expr.nin_subst_ereg (n : Expr) (e : Event) (m : Expr) (fresh : e ∉ n.usedERegs) :
    n.substEReg e m = n :=
  Proofs.Semantics.PwT.Expr.nin_subst_ereg n e m fresh

/-- Literal substitution removes exactly the listed names from the support. -/
theorem Expr.mem_bound (m : Expr) (xs : List (Event × Value)) (e : Event) :
    e ∈ (m.substERegValList xs).usedERegs ↔ e ∈ m.usedERegs ∧ e ∉ xs.map Prod.fst :=
  Proofs.Semantics.PwT.Expr.mem_bound m xs e

theorem Expr.nin_bind (m : Expr) (xs : List (Event × Value))
    (fresh : ∀ e ∈ m.usedERegs, e ∉ xs.map Prod.fst) : m.substERegValList xs = m :=
  Proofs.Semantics.PwT.Expr.nin_bind m xs fresh

theorem Expr.subst_ereg_val_list_ereg (e : Event) (xs : List (Event × Value)) :
    (Expr.ereg e).substERegValList xs = .ereg e ∨
      ∃ v, (e, v) ∈ xs ∧ (Expr.ereg e).substERegValList xs = .val v :=
  Proofs.Semantics.PwT.Expr.subst_ereg_val_list_ereg e xs

theorem Expr.bind_hit {xs : List (Event × Value)} (fn : Functional xs)
    {e : Event} {v : Value} (hit : (e, v) ∈ xs) : (Expr.ereg e).substERegValList xs = .val v :=
  Proofs.Semantics.PwT.Expr.bind_hit fn hit

/-- Binding must also act on the replacement, which can mention a read name. -/
theorem Expr.bind_substReg (n : Expr) (r : Reg) (m : Expr) (xs : List (Event × Value)) :
    (n.substReg r m).substERegValList xs =
      (n.substERegValList xs).substReg r (m.substERegValList xs) :=
  Proofs.Semantics.PwT.Expr.bind_substReg n r m xs

theorem Expr.compose_subst_ereg_val_list_subst_reg (n : Expr) (r : Reg)
    {xs : List (Event × Value)} (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    (n.substReg r (.ereg e)).substERegValList xs = (n.substERegValList xs).substReg r (.val v) :=
  Proofs.Semantics.PwT.Expr.compose_subst_ereg_val_list_subst_reg n r fn hit

/-! ## Formula support and syntax (Formula.v) -/

/-- One map applies the list to every expression, preserving the formula tree. -/
theorem Formula.subst_ereg_val_list_alt (p : Formula) (xs : List (Event × Value)) :
    p.substERegValList xs = p.mapExpr (Expr.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_alt p xs

theorem Formula.used_regs_subst_reg (p : Formula) (r : Reg) (m : Expr) (s : Reg) :
    s ∈ (p.substReg r m).usedRegs ↔
      (s ∈ p.usedRegs ∧ s ≠ r) ∨ (r ∈ p.usedRegs ∧ s ∈ m.usedRegs) :=
  Proofs.Semantics.PwT.Formula.used_regs_subst_reg p r m s

theorem Formula.used_eregs_subst_reg (p : Formula) (r : Reg) (m : Expr) (e : Event) :
    e ∈ (p.substReg r m).usedERegs ↔
      e ∈ p.usedERegs ∨ (r ∈ p.usedRegs ∧ e ∈ m.usedERegs) :=
  Proofs.Semantics.PwT.Formula.used_eregs_subst_reg p r m e

theorem Formula.subst_reg_same_reg (p : Formula) (r : Reg) : p.substReg r (.reg r) = p :=
  Proofs.Semantics.PwT.Formula.subst_reg_same_reg p r

theorem Formula.nin_subst_reg (p : Formula) (r : Reg) (m : Expr) (fresh : r ∉ p.usedRegs) :
    p.substReg r m = p :=
  Proofs.Semantics.PwT.Formula.nin_subst_reg p r m fresh

theorem Formula.mem_bound (p : Formula) (xs : List (Event × Value)) (e : Event) :
    e ∈ (p.substERegValList xs).usedERegs ↔ e ∈ p.usedERegs ∧ e ∉ xs.map Prod.fst :=
  Proofs.Semantics.PwT.Formula.mem_bound p xs e

theorem Formula.nin_subst_ereg_val_list (p : Formula) (xs : List (Event × Value))
    (fresh : ∀ e ∈ p.usedERegs, e ∉ xs.map Prod.fst) : p.substERegValList xs = p :=
  Proofs.Semantics.PwT.Formula.nin_subst_ereg_val_list p xs fresh

theorem Formula.bind_substReg (p : Formula) (r : Reg) (m : Expr) (xs : List (Event × Value)) :
    (p.substReg r m).substERegValList xs =
      (p.substERegValList xs).substReg r (m.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.bind_substReg p r m xs

theorem Formula.subst_ereg_val_list_subst_reg_commute (p : Formula) (r : Reg) (m : Expr)
    (xs : List (Event × Value)) (fresh : ∀ e ∈ m.usedERegs, e ∉ xs.map Prod.fst) :
    (p.substReg r m).substERegValList xs = (p.substERegValList xs).substReg r m :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_subst_reg_commute p r m xs fresh

theorem Formula.compose_subst_ereg_val_list_subst_reg (p : Formula) (r : Reg)
    {xs : List (Event × Value)} (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    (p.substReg r (.ereg e)).substERegValList xs = (p.substERegValList xs).substReg r (.val v) :=
  Proofs.Semantics.PwT.Formula.compose_subst_ereg_val_list_subst_reg p r fn hit

/-! ## Changing the list or the postcondition -/

theorem Formula.subst_ereg_val_list_app (p : Formula) (xs ys : List (Event × Value)) :
    p.substERegValList (xs ++ ys) = (p.substERegValList ys).substERegValList xs :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_app p xs ys

/-- Extensional equality of functional lists gives syntactic equality. -/
theorem Formula.subst_ereg_val_list_eqv_func_lists (p : Formula) {xs ys : List (Event × Value)}
    (fn : Functional xs) (eq : ∀ ev, ev ∈ xs ↔ ev ∈ ys) :
    p.substERegValList xs = p.substERegValList ys :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_eqv_func_lists p fn eq

theorem Formula.subst_ereg_val_list_extract (p : Formula) {xs : List (Event × Value)}
    (fn : Functional xs) {e : Event} {v : Value} (hit : (e, v) ∈ xs) :
    p.substERegValList xs = (p.substERegVal e v).substERegValList xs :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_extract p fn hit

theorem Formula.subst_ereg_val_list_conj (p q : Formula) (xs : List (Event × Value)) :
    (p.conj q).substERegValList xs = (p.substERegValList xs).conj (q.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_conj p q xs

theorem Formula.subst_ereg_val_list_impl (p q : Formula) (xs : List (Event × Value)) :
    (p.impl q).substERegValList xs = (p.substERegValList xs).impl (q.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_impl p q xs

theorem Formula.subst_ereg_val_list_conj_list (ps : List Formula) (xs : List (Event × Value)) :
    (Formula.conjList ps).substERegValList xs = Formula.conjList (ps.map (Formula.substERegValList xs)) :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_conj_list ps xs

/-- Lifting equivalence or entailment needs no functionality or freshness premise. -/
theorem pt_substERegValList (xs : List (Event × Value)) : IsPT (Formula.substERegValList xs) :=
  Proofs.Semantics.PwT.pt_substERegValList xs

theorem Formula.entails_resp_subst_ereg_val_list {p q : Formula} (xs : List (Event × Value))
    (h : p.Entails q) : (p.substERegValList xs).Entails (q.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.entails_resp_subst_ereg_val_list xs h

theorem Formula.subst_ereg_val_list_more {p q : Formula} (xs : List (Event × Value))
    (h : p.Equiv q) : (p.substERegValList xs).Equiv (q.substERegValList xs) :=
  Proofs.Semantics.PwT.Formula.subst_ereg_val_list_more xs h

end Silmaril.Semantics.PwT
