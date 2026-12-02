module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Selection

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ResultRel)
open Example18.OpenCall.Context.Coherent
open Example18.OpenCall.Context.Coherent.Pool (Component Compatible)
open Example18.OpenCall.Context.Coherent.Pool.Growing
open Example18.OpenCall.Context.Whole.EmptyMain (local_replay)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

private theorem active (sync : Synchronous slots) {r : Nat → Nat} {t s : Example18.Pool}
    (held : Related slots r t s) {i : Nat} (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, atS⟩ := live
  have existsT : ∃ a, t.threads[i]? = some a := by
    have inRange := held.1.symm ▸ bound atS
    exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨inRange, rfl⟩⟩
  obtain ⟨a, atT⟩ := existsT
  cases a with
  | inl a => exact ⟨a, atT⟩
  | inr v =>
    have atSlot := held.2 i _ _ atT atS
    cases atSlot with
    | ordinary slot =>
      rcases slot with ⟨a, b, ta, sb, rel⟩ | ⟨_, _, _, bad, _⟩
      · obtain ⟨_, done⟩ := sync rel (is_return ta)
        simp [asThread, done] at sb
      · cases bad

def simulation (compat : Compatible slots) (sync : Synchronous slots) :
    Fair.IndexedSimulation target source where
  related := Related slots
  active := by
    intro r t s i held live
    exact active (slots := slots) sync held live
  sourceGuard := fun _ => True
  after := fun _ _ => trivial
  step := by
    intro _ _ _ _ i _ held _ actual
    obtain ⟨n, r', s', run, next, smaller, kept⟩ := selected compat held actual
    refine ⟨n, r', s', run, next, fun h => (smaller h).1, ?_⟩
    intro j old omitted
    by_cases here : j = i
    · subst j
      have zero : n = 0 := by simpa using omitted
      exact ⟨Nat.le_of_lt (smaller zero).2, fun _ => (smaller zero).2⟩
    · rw [kept j old (.inl here)]
      exact ⟨Nat.le_refl _, fun h => (here h).elim⟩

theorem match_rounds (compat : Compatible slots) (sync : Synchronous slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, Related slots (ranks n) (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (matched.schedule n) :=
  by
    let sim := simulation (slots := slots) compat sync
    have seed : sim.related r t s := held
    exact Fair.match_indexed_rounds sim seed trivial run fair

theorem match_steps (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} (held : Related slots r t s) (run : Finite.Steps target t schedule last) :
    ∃ js r' s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧ Related slots r' last s' := by
  induction run generalizing r s with
  | refl => exact ⟨[], r, s, .nil, .refl, held⟩
  | cons step _ ih =>
    obtain ⟨n, r', s', front, paired, _, _⟩ := selected compat held step
    obtain ⟨js, r'', s'', aligned, tail, endRel⟩ := ih paired
    exact ⟨_, r'', s'', .cons n aligned, Finite.append front tail, endRel⟩

theorem target_safe (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    (held : Related slots r t s) : Finite.Safe target t := by
  intro _ _ run i e atT
  obtain ⟨_, _, _, _, _, here⟩ := match_steps compat held run
  obtain ⟨b, atS⟩ := source_at here atT
  have atSlot := here.2 i (.inl e) b atT atS
  cases atSlot with
  | ordinary slot =>
    obtain ⟨next, state, actual⟩ := ordinary_ready slot rfl
    exact ⟨[], _, empty_step_iff.mpr (.run atT actual)⟩
  | pending parent child => exact ⟨_, _, fork_selected atT⟩

theorem match_return (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} {i : Nat} {v : Source.Result}
    (held : Related slots r t s) (run : Finite.Steps target t schedule last)
    (found : last.threads[i]? = some (.inr v)) :
    ∃ js s' w, Finite.Steps source s js s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w := by
  obtain ⟨_, _, matched, _, pre, atLast⟩ := match_steps compat held run
  obtain ⟨b, atS⟩ := source_at atLast found
  have atSlot := atLast.2 i _ _ found atS
  cases atSlot with
  | ordinary slot =>
    rcases slot with ⟨a, b, atA, rfl, rel⟩ | ⟨_, w, eq, rfl, _, _, seen⟩
    · obtain ⟨n, w, back, trace, _, seen, _⟩ := (slots i).finish rel (is_return atA)
      have result : asThread w.toExpr = .inr w := by cases w <;> rfl
      have replay := local_replay trace
      rw [result] at replay
      have tail := Finite.of_scheduled (replay.toPool atS)
      exact ⟨_, _, w, Finite.append pre tail, List.getElem?_set_self (bound atS), seen⟩
    · cases eq
      exact ⟨_, matched, w, pre, atS, seen⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
