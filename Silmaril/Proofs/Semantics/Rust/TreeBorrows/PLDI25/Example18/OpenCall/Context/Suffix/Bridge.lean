module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open PhaseScheduler (Model Active CleanupPhase PostExit afterFree)
open Source (PrimStep Steps)

private theorem asThread_injective {a b : Source.Expr} (same : asThread a = asThread b) : a = b := by
  have fromResult {e : Source.Expr} {v : Source.Result} (eq : e.toResult = some v) : e = v.toExpr := by
    cases e <;> first | cases eq; rfl | contradiction
  cases atA : a.toResult <;> cases atB : b.toResult <;> simp [asThread, atA, atB] at same
  · exact same
  · subst_vars
    exact (fromResult atA).trans (fromResult atB).symm

private theorem trace_of_activation {program : Program} {n : Nat} {first last : Thread}
    {s next : Sparse.State} (run : Concurrent.LocalSteps (Activation.Step program) n first s last next)
    {a : Source.Expr} (input : asThread a = first) :
    ∃ b, asThread b = last ∧ Steps (Entry.Scheduled.Head program) n a s b next := by
  induction run generalizing a with
  | refl => exact ⟨a, input, rfl, rfl⟩
  | @cons e after last state state' final n edge _ ih =>
    have eq : a = e := by
      cases ready : a.toResult with
      | none => simpa [asThread, ready] using input
      | some _ => simp [asThread, ready] at input
    subst a
    obtain ⟨nextExpr, step, nextAt⟩ := (Entry.Scheduled.activation_step_iff ⟨_, _, edge⟩).mpr edge
    obtain ⟨b, atB, run⟩ := ih nextAt.symm
    exact ⟨b, atB, nextExpr, state', step, run⟩

private theorem cleanup_return {m : Model} {t s : PhaseScheduler.Slot} {v : Source.Result}
    (phase : CleanupPhase m t s) (done : t.1 = .inr v) :
    v = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | cleanup => cases done
  | published => cases done
  | exit => cases done
  | ended => cases done
  | returned post => cases done; exact ⟨rfl, rfl, post⟩

theorem cleanup_at {m : Model} {rel : ResultRel} (zero : m.scalarRel (.integer 0) (.integer 0))
    (empty : rel (.val []) (.val [])) {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) :
    MatchAt m.targetProgram m.sourceProgram (CleanupWorld m) rel n (Callee.rank (asThread a)) a t b s := by
  induction n generalizing a b t s with
  | zero => exact ⟨_, _, phase⟩
  | succ n ih =>
    refine ⟨⟨_, _, phase⟩, ?_⟩
    cases ready : a.toResult with
    | some v =>
      obtain ⟨rfl, atB, _⟩ := cleanup_return (v := v) phase (by simp [asThread, ready])
      have eq : b = (.val [] : Source.Expr) := asThread_injective atB
      subst b
      exact .inl ⟨_, .val [], 0, s, rfl, ⟨rfl, rfl⟩, ⟨_, _, phase⟩, empty⟩
    | none =>
      have atA : asThread a = .inl a := by simp [asThread, ready]
      obtain ⟨out, next, act⟩ := PhaseScheduler.cleanup_progress zero phase atA
      have progress : Concurrent.Reducible (Activation.Step m.targetProgram) t a := ⟨out, next, act⟩
      obtain ⟨c, edge, _⟩ := (Entry.Scheduled.activation_step_iff progress).mpr act
      refine .inr ⟨rfl, ⟨c, next, edge⟩, ?_⟩
      intro outT nextT actual
      have leaf := (Entry.Scheduled.activation_step_iff progress).mp ⟨outT, actual, rfl⟩
      obtain ⟨count, peer, nextS, run, rest, rank⟩ := PhaseScheduler.cleanup_match zero phase atA leaf
      obtain ⟨outS, rfl, trace⟩ := trace_of_activation run rfl
      exact ⟨count, _, outS, nextS, trace, rank, ih rest⟩

private theorem close_lookup (pick : Source.Result × Source.Result → Source.Result) {env : Environment}
    {name : String} {values : Source.Result × Source.Result} (found : env.lookup name = some values) :
    close (side pick env) (.var name) = (pick values).toExpr := by
  induction env with
  | nil => cases found
  | cons entry rest ih =>
    obtain ⟨x, result⟩ := entry
    by_cases same : name = x
    · subst x
      have eq : result = values := by simpa using found
      subst result
      change close (side pick rest) ((.var name : Source.Expr).subst name (pick values)) = _
      rw [Expr.subst.eq_1, ite_eq_left rfl]
      exact close_result _ _
    · have different : (name == x) = false := by simpa using same
      have restFound : rest.lookup name = some values := by simpa [List.lookup, different] using found
      change close (side pick rest) ((.var name : Source.Expr).subst x (pick result)) = _
      rw [Expr.subst.eq_1, ite_eq_right same]
      exact ih restFound

private theorem close_suffixWith (env : List (String × Source.Result)) (cell token : Source.Expr) (target : Bool) :
    close env (suffixWith cell token target) = suffixWith (close env cell) (close env token) target := by
  have subst (x : String) (r : Source.Result) (a b : Source.Expr) :
      (suffixWith a b target).subst x r = suffixWith (a.subst x r) (b.subst x r) target := by
    cases target <;> simp [suffixWith, seq, Expr.subst.eq_13, Expr.subst.eq_11,
      Expr.subst.eq_3, Expr.subst.eq_17, Expr.subst.eq_10, Expr.subst.eq_7, Expr.subst.eq_9]
  induction env generalizing cell token with
  | nil => rfl
  | cons entry rest ih =>
    change close rest ((suffixWith cell token target).subst entry.1 entry.2) = _
    rw [subst]
    exact ih _ _

theorem close_suffix {m : Model} {env : Environment} {t s : Sparse.State}
    (initial : CleanupEntry m env t s) (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (openSuffix target) =
      OpenCall.afterG m.cell m.call target := by
  unfold openSuffix
  rw [close_suffixWith, close_lookup _ initial.1, close_lookup _ initial.2.1]
  cases target <;> rfl

theorem open_cleanup (m : Model) {rel : ResultRel}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val [])) :
    OpenFrom m.targetProgram m.sourceProgram (CleanupEntry m) (CleanupWorld m) rel
      (openSuffix true) (openSuffix false) := by
  intro env _ t s initial
  have target : close (side Prod.fst env) (openSuffix true) = m.restGT := close_suffix initial true
  have source : close (side Prod.snd env) (openSuffix false) = m.restGS := close_suffix initial false
  rw [target, source]
  exact ⟨_, fun n => cleanup_at zero empty (CleanupPhase.cleanup initial.2.2)⟩

theorem cleanup_first_in_frame {m : Model} {rel : ResultRel} {k l : Source.Frame}
    (frame : FrameRule m.targetProgram m.sourceProgram (CleanupWorld m) rel k l)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val []))
    {t s nextT : Sparse.State} {outT : Source.Expr} (active : Active m t s)
    (actual : PrimStep (Entry.Scheduled.Head m.targetProgram) (k.fill m.restGT) t outT nextT []) :
    ∃ nextS, Steps (Entry.Scheduled.Head m.sourceProgram) 5 (l.fill m.restGS) s (l.fill (afterFree m.call)) nextS ∧
      AtAll m.targetProgram m.sourceProgram (CleanupWorld m) rel outT nextT (l.fill (afterFree m.call)) nextS := by
  have progress := PhaseScheduler.cleanup_progress zero (CleanupPhase.cleanup active) (e := m.restGT) rfl
  have enabled := progress
  obtain ⟨_, _, ready⟩ := enabled
  obtain ⟨_, witness, _⟩ := (Entry.Scheduled.activation_step_iff progress).mpr ready
  obtain ⟨a, step, rfl⟩ := focus_under_frame k witness actual
  have inner := (Entry.Scheduled.activation_step_iff progress).mp ⟨a, step, rfl⟩
  obtain ⟨nextS, trace, phase⟩ := PhaseScheduler.cleanup_first_match zero active inner
  obtain ⟨b, atB, steps⟩ := trace_of_activation trace rfl
  have eq : b = afterFree m.call := asThread_injective atB
  subst b
  exact ⟨nextS, plug_trace l steps, _, fun n => closed_frame_at frame (cleanup_at zero empty (n := n) phase)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix
