module

public import Silmaril.Semantics.PwT.Frontend.Terms.Defs
public import Silmaril.Semantics.PwT.Formula.Thms
import Silmaril.Proofs.Semantics.PwT.Frontend.Terms

public section

namespace Silmaril.Semantics.PwT.Frontend

theorem atom_pull (f : Names) (w : World) (a : Expr) :
    (f.atom a).eval w = a.eval (f.pull w) :=
  Proofs.Semantics.PwT.Frontend.atom_pull f w a

theorem formula_pull (f : Names) (w : World) (p : Formula) :
    (f.formula p).eval w = p.eval (f.pull w) :=
  Proofs.Semantics.PwT.Frontend.formula_pull f w p

theorem formula_comp (g f : Names) (p : Formula) :
    g.formula (f.formula p) = (g.comp f).formula p :=
  Proofs.Semantics.PwT.Frontend.formula_comp g f p

theorem formula_id (p : Formula) : ({} : Names).formula p = p :=
  Proofs.Semantics.PwT.Frontend.formula_id p

theorem atoms_bind (t : Term) (σ : Expr → Term) :
    (t.bind σ).atoms = t.atoms.flatMap (fun a => (σ a).atoms) :=
  Proofs.Semantics.PwT.Frontend.atoms_bind t σ

theorem rename_id (t : Term) : t.rename {} = t :=
  Proofs.Semantics.PwT.Frontend.rename_id t

theorem rename_comp (t : Term) (g f : Names) :
    (t.rename f).rename g = t.rename (g.comp f) :=
  Proofs.Semantics.PwT.Frontend.rename_comp t g f

theorem rename_support (t : Term) (f : Names) :
    (t.rename f).regs = t.regs.map f.reg ∧ (t.rename f).events = t.events.map f.event :=
  Proofs.Semantics.PwT.Frontend.rename_support t f

theorem rename_substReg (t m : Term) (f : Names) (r : Reg) (inj : Function.Injective f.reg) :
    (t.substReg r m).rename f = (t.rename f).substReg (f.reg r) (m.rename f) :=
  Proofs.Semantics.PwT.Frontend.rename_substReg t m f r inj

theorem rename_substEvent (t m : Term) (f : Names) (e : Event) (inj : Function.Injective f.event) :
    (t.substEvent e m).rename f = (t.rename f).substEvent (f.event e) (m.rename f) :=
  Proofs.Semantics.PwT.Frontend.rename_substEvent t m f e inj

theorem eval_bind (t : Term) (σ : Expr → Term) (w u : World)
    (h : ∀ a, (σ a).eval w = a.eval u) : (t.bind σ).eval w = t.eval u :=
  Proofs.Semantics.PwT.Frontend.eval_bind t σ w u h

theorem eval_rename (t : Term) (f : Names) (w : World) :
    (t.rename f).eval w = t.eval (f.pull w) :=
  Proofs.Semantics.PwT.Frontend.eval_rename t f w

theorem eval_substReg (t m : Term) (r : Reg) (w : World) :
    (t.substReg r m).eval w = t.eval (w.setReg r (m.eval w)) :=
  Proofs.Semantics.PwT.Frontend.eval_substReg t m r w

theorem eval_substEvent (t m : Term) (e : Event) (w : World) :
    (t.substEvent e m).eval w = t.eval (w.setEReg e (m.eval w)) :=
  Proofs.Semantics.PwT.Frontend.eval_substEvent t m e w

theorem eval_support (t : Term) (w u : World)
    (hr : ∀ r ∈ t.regs, w.reg r = u.reg r)
    (he : ∀ e ∈ t.events, w.ereg e = u.ereg e) : t.eval w = t.eval u :=
  Proofs.Semantics.PwT.Frontend.eval_support t w u hr he

/-- At each world, an atom context depending only on its argument's value
lifts to the same function on evaluated trees. -/
theorem eval_lower (t : Term) (w : World) (k : Expr → Formula) (F : Value → Bool)
    (h : ∀ a, (k a).eval w = F (a.eval w)) : (t.lower k).eval w = F (t.eval w) :=
  Proofs.Semantics.PwT.Frontend.eval_lower t w k F h

theorem holds_test (t : Term) (w : World) : t.test.Holds w ↔ t.eval w ≠ 0 :=
  Proofs.Semantics.PwT.Frontend.holds_test t w

theorem holds_matchesValue (t : Term) (v : Value) (w : World) :
    (t.matchesValue v).Holds w ↔ t.eval w = v :=
  Proofs.Semantics.PwT.Frontend.holds_matchesValue t v w

theorem eval_assignPT (r : Reg) (t : Term) (p : Formula) (w : World) :
    (t.assignPT r p).eval w = p.eval (w.setReg r (t.eval w)) :=
  Proofs.Semantics.PwT.Frontend.eval_assignPT r t p w

theorem eval_storePT (x : Cell) (t : Term) (enabled p : Formula) (w : World) :
    (t.storePT x enabled p).eval w =
      p.eval ((w.setQ x.id (enabled.eval w)).setLoc x.id (t.eval w)) :=
  Proofs.Semantics.PwT.Frontend.eval_storePT x t enabled p w

/-- Substitution in a deep test agrees with the assignment transformer
on its compiled formula, even for RHSs that read the destination. -/
theorem assignPT_test (r : Reg) (rhs test : Term) :
    (rhs.assignPT r test.test).Equiv (test.substReg r rhs).test :=
  Proofs.Semantics.PwT.Frontend.assignPT_test r rhs test

/-! ## Renaming effects -/

theorem test_rename (f : Names) (t : Term) :
    (t.rename f).test.Equiv (f.formula t.test) :=
  Proofs.Semantics.PwT.Frontend.test_rename f t

theorem assignPT_rename (f : Names) (inj : Function.Injective f.reg)
    (r : Reg) (t : Term) (p : Formula) :
    ((t.rename f).assignPT (f.reg r) (f.formula p)).Equiv (f.formula (t.assignPT r p)) :=
  Proofs.Semantics.PwT.Frontend.assignPT_rename f inj r t p

theorem storePT_rename (f : Names) (inj : Function.Injective f.loc)
    (x : Cell) (t : Term) (en p : Formula) :
    ((t.rename f).storePT ⟨f.loc x.id⟩ (f.formula en) (f.formula p)).Equiv
      (f.formula (t.storePT x en p)) :=
  Proofs.Semantics.PwT.Frontend.storePT_rename f inj x t en p

/-! ## Byte arithmetic -/

theorem eval_byteAdd (t : Term) (k : UInt8) (outside : Term) (w : World) :
    (t.byteAdd k outside).eval w =
      if t.eval w < 256 then (UInt8.ofNat (t.eval w) + k).toNat else outside.eval w :=
  Proofs.Semantics.PwT.Frontend.eval_byteAdd t k outside w

theorem events_byteAdd (t : Term) (k : UInt8) (outside : Term)
    (ht : t.events = []) (ho : outside.events = []) : (t.byteAdd k outside).events = [] :=
  Proofs.Semantics.PwT.Frontend.events_byteAdd t k outside ht ho

end Silmaril.Semantics.PwT.Frontend
