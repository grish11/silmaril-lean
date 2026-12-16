module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Syntax
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Switch

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)
open SSA.TypeModel (Reach rel)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V} {Γ : SSA.Ctx (sig D)}

private theorem continue_eq (v : Program D g a Γ)
    (k : Program D (g ++ [a]) b (packet a :: frame g :: Γ))
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interp (continueWith v k) (d, (env, s)) =
      sequence ((interpretation M).interp v (d, (env, s))) fun (r : Carry M a) =>
        (interpretation M).interp k (((d, (env, s)), r), (env.snoc r.1, r.2)) := by
  erw [continueWith, SSA.Interp.interp]
  repeat' erw [SSA.Interp.interp]
  repeat' first | erw [rel.pure_bind] | erw [rel.reidx_pure]
  rfl

private theorem pop_image {S : SSA.Sig} (I : SSA.Interp S rel.{0}) {Δ : SSA.Ctx S}
    (p : S.POp) (t : SSA.Tm S .imp Δ (S.psrc p)) (d : I.ctx Δ) :
    I.interp (.pop p t) d = I.pop p '' I.interp t d := by
  rw [SSA.Interp.interp]
  change {y | ∃ x ∈ I.interp t d, y = I.pop p x} = _
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, eq_comm]

/-- The ambient context is retained by relational λ_iter. -/
private theorem run_reach {X Y Z : Type} (f : Z × X → Set (Y ⊕ X)) (d : Z) (x : X) (y : Y) :
    SSA.TypeModel.Rel.Run f d x y ↔ Reach (fun z => f (d, z)) x y := by
  constructor
  · intro h
    induction h with
    | done h => exact .done h
    | step h _ ih => exact .step h ih
  · intro h
    induction h with
    | done h => exact .done h
    | step h _ ih => exact .step h ih

theorem loopBody_eq (t : Program D [a] (.control 2 :: a) (packet a :: Γ))
    (d : (interpretation M).ctx Γ) (p : Carry M a) :
    (interpretation M).interp (loopBody t) (d, p) =
      turn M '' (interpretation M).interp t ((d, p), ((p.1, .unit), p.2)) := by
  erw [loopBody, pop_image]
  repeat' erw [SSA.Interp.interp]
  erw [rel.pure_bind_pure, rel.pure_bind]
  rfl

private theorem iterate_eq (w : Operands g a)
    (t : Program D [a] (.control 2 :: a) (packet a :: frame g :: Γ))
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interp (iterate w t) (d, (env, s)) =
      {z | Reach (fun p => (interpretation M).interp (loopBody t) ((d, (env, s)), p))
        (w.read .nil env, s) z} := by
  unfold iterate
  generalize loopBody t = u
  erw [SSA.Interp.interp, SSA.Interp.interp, SSA.Interp.interp,
    rel.pure_bind_pure, rel.pure_bind]
  exact Set.ext fun y => run_reach ((interpretation M).interp u) (d, (env, s)) (w.read .nil env, s) y

theorem compile_correct (c : Code D g b)
    (d : (interpretation M).ctx Γ) (env : Env M g) (s : M.State) :
    (interpretation M).interp (compile c (Γ := Γ)) (d, (env, s)) = run M c env s := by
  induction c generalizing Γ s with
  | «yield» w =>
    erw [compile, run]
    repeat' erw [SSA.Interp.interp]
    erw [rel.pure_bind_pure, rel.pure_bind_pure]
    rfl
  | prim f w k ih =>
    erw [compile, continue_eq, run]
    refine congrArg₂ sequence ?_ (funext fun r => ih _ _ _)
    repeat' erw [SSA.Interp.interp]
    erw [rel.pure_bind_pure, rel.pure_bind]
    rfl
  | choose w arms k ha hk =>
    erw [compile, continue_eq, run]
    cases hw : w.read .nil env with
    | cons i x =>
      refine congrArg₂ sequence ?_ (funext fun r => hk _ _ _)
      refine (select_eq (interpretation M) _ _ _ _ i.down ((x, .unit), s) ?_).trans (ha i.down _ _ _)
      repeat' erw [SSA.Interp.interp]
      erw [rel.pure_bind_pure]
      change {Ordered.action (layout M) (.select w) (env, s)} = _
      erw [Ordered.action, hw]
      rfl
  | @feedback g a b w body k hb hk =>
    erw [compile, continue_eq, run, iterate_eq]
    refine congrArg₂ sequence ?_ (funext fun r => hk _ _ _)
    have eq : (fun p => (interpretation M).interp (loopBody (Γ := frame g :: Γ) (compile body)) ((d, (env, s)), p)) =
        activation M (run M body) := by
      funext p
      erw [loopBody_eq, hb]
      rfl
    erw [eq]
    rfl

end Silmaril.MLIRSSA.Ordered.Loops.Proofs
