module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Semantics.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Semantics

/-! # Exact finite outcomes of lowering, including the label-free case -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope
open LambdaSSA.Semantics (Env)
open LetCase.LocallyNameless (Tm)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {n m l k b e : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α}
  {s t : σ} {v : Value α} {out : Nat}

theorem Operand.eval_native {bound : LetCase.Semantics.BoundEnv α n}
    (h : Morphism.CaseSSA.EnvAgrees env bound) (a : Operand p Φ n) :
    Operand.Eval instr env a s v t ↔ LetCase.Semantics.Eval instr Empty.elim bound a.expand s v t := by
  rw [← Morphism.CaseSSA.erase_caseEval_iff h, Operand.erase_expand]

/-- Field order is the index order, including the effects of discarded fields. -/
theorem Operand.eval_get_tuple (f : Spelling p k) (i : Fin k) (a : Fin k → Operand p Φ n) :
    Operand.Eval instr env (.get f i (.tuple f a)) s v t ↔
      ∃ xs, Sequence (fun j => Operand.Eval instr env (a j)) s xs t ∧ xs i = v :=
  Expr.eval_get_tuple f i (fun j => (a j).erase)

/-- The tree decoder and the flat decoder coincide as raw code at every positive arity. -/
theorem Flat.erase_dispatch (target : Fin l) (a : Tm Empty Φ n)
    (r : Fin (k + 1) → LambdaSSA.Flat Φ l (n + 1)) :
    (dispatch target a r).erase = Region.dispatch (Morphism.CaseSSA.erase a) (fun i => (r i).erase) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.erase_dispatch target a r

/-- No injectivity, determinism or typing hypothesis is needed for finite jumps. -/
theorem Flat.step_iff (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    LambdaSSA.Semantics.Region.Eval instr env (r.expandTo ι target).erase s out v t ↔
      ∃ i, out = (ι i).val ∧ Step instr env r s i v t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.step_iff ι target r

theorem Flat.no_jump (r : Flat p Φ 0 n) (target : Fin m) :
    ¬ LambdaSSA.Semantics.Region.Eval instr env (r.expandTo Fin.elim0 target).erase s out v t :=
  fun h => ((step_iff Fin.elim0 target r).mp h).elim (fun i _ => i.elim0)

theorem Flat.empty_switch (target : Fin l) (f : Spelling p 0) (a : Operand p Φ n)
    (r : Fin 0 → Flat p Φ l (n + 1)) :
    ¬ LambdaSSA.Semantics.Region.Eval instr env ((switch f a r).expand target).erase s out v t := by
  intro h
  cases h with | br ha => cases ha

/-- The full capture environment, exit index, value and final state are retained. -/
theorem FiniteCFG.eval_iff (g : FiniteCFG p Φ b e n) (target : Fin (b + e)) :
    LambdaSSA.Semantics.Region.Eval instr env (g.expand target).erase s out v t ↔
      ∃ i, out = i.val ∧ Eval instr env g s i v t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.eval_iff g target

theorem FiniteCFG.target_independent (g : FiniteCFG p Φ b e n) (x y : Fin (b + e)) :
    LambdaSSA.Semantics.Region.Eval instr env (g.expand x).erase s out v t ↔
      LambdaSSA.Semantics.Region.Eval instr env (g.expand y).erase s out v t :=
  (g.eval_iff x).trans (g.eval_iff y).symm

theorem FiniteCFG.pad_unreachable (g : FiniteCFG p Φ 0 0 n) :
    ¬ LambdaSSA.Semantics.Region.Eval instr env g.pad.entry.erase s out v t :=
  g.entry.no_jump 0

theorem FiniteCFG.pad_no_exit (g : FiniteCFG p Φ 0 0 n) :
    ¬ LambdaSSA.Semantics.Region.Eval instr env g.pad.erase s out v t := by
  intro h
  cases h with | cfg entry _ => exact g.pad_unreachable entry

end Silmaril.SSA.IndexedLambdaSSA
