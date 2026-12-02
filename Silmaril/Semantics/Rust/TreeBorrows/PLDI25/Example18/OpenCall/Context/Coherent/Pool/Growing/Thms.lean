module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Selection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open OpenCall (Program ResultRel)
open Entry.Interleaved.FinitePools
open Entry.Interleaved.FinitePools.Fork
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

variable {target source : Program} {observe : ResultRel}
variable {slots : Nat → Component target source observe}

/-- Register the child witness only at the fresh index. Every old rank, including the
selected parent rank, stays fixed. -/
theorem register_child {r : Nat → Nat} {t s : Example18.Pool} {i rChild : Nat}
    {a b parentT parentS : Thread} {ct cs : Source.Expr}
    (held : Related slots r t s) (atT : t.threads[i]? = some a) (atS : s.threads[i]? = some b)
    (parent : SlotRelated (slots i) (r i) parentT parentS t.state s.state)
    (child : SlotRelated (slots t.threads.length) rChild (asThread ct) (asThread cs) t.state s.state) :
    Related slots (register r t.threads.length rChild)
      (replaceAndAppend t i parentT t.state [ct]) (replaceAndAppend s i parentS s.state [cs]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.register_child
    held atT atS parent child

/-- Match every actual selected step on the growing physical pools. An unmatched selection
strictly decreases its original slot rank and cannot spawn. A birth preserves all old
ranks. -/
theorem selected (compat : Compatible slots)
    {r : Nat → Nat} {t s t' : Example18.Pool} {i : Nat} {spawned : List Source.Expr}
    (held : Related slots r t s) (actual : Fork.Step target t i spawned t') :
    ∃ n r' s', Finite.Steps source s (List.replicate n i) s' ∧ Related slots r' t' s' ∧
      (n = 0 → spawned = [] ∧ r' i < r i) ∧
      ∀ j, j < t.threads.length → (j ≠ i ∨ spawned ≠ []) → r' j = r j :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.selected
    compat held actual

/-- Keep the original physical schedule indices and match a finite prefix, including births. -/
theorem match_steps (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} (held : Related slots r t s) (run : Finite.Steps target t schedule last) :
    ∃ js r' s', MatchesSchedule schedule js ∧ Finite.Steps source s js s' ∧ Related slots r' last s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_steps
    compat held run

/-- Every live target selection is enabled at each reachable pool. -/
theorem target_safe (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    (held : Related slots r t s) : Finite.Safe target t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.target_safe
    compat held

/-- Match a finite result at its original or newly born physical slot. -/
theorem match_return (compat : Compatible slots) {r : Nat → Nat} {t s last : Example18.Pool}
    {schedule : List Nat} {i : Nat} {v : Source.Result}
    (held : Related slots r t s) (run : Finite.Steps target t schedule last)
    (found : last.threads[i]? = some (.inr v)) :
    ∃ js s' w, Finite.Steps source s js s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_return
    compat held run found

/-- Physically finish one source slot, retain all other ranks and transport
the finish effect through every other slot and deferred child witness. -/
theorem finish (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) :
    ∃ n r' s' w, Concurrent.PoolSteps (Entry.Scheduled.Step source) s (List.replicate n i) s' ∧
      Related slots r' t s' ∧ s'.threads[i]? = some (.inr w) ∧ observe v w ∧
      ∀ j, j ≠ i → r' j = r j :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.finish compat held atT

/-- The actual results of two already returned slots satisfy the observation. -/
theorem observe_returned (compat : Compatible slots) {r : Nat → Nat} {t s : Example18.Pool}
    {i : Nat} {v w : Source.Result} (held : Related slots r t s)
    (atT : t.threads[i]? = some (.inr v)) (atS : s.threads[i]? = some (.inr w)) :
    observe v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.observe_returned
    compat held atT atS

/-- Reblock actual growing rounds, with a selected source completion when
an owed slot's target has returned. Boundaries advance through nonempty
intervals of target rounds and retain the physical schedule provenance. -/
theorem match_rounds (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s)
    (run : Fair.Run target t) (fair : run.Fair) :
    ∃ matched : Fair.Run source s, matched.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, Related slots (ranks n) (run.pool (index n)) (matched.pool n)) ∧
        ∀ n, index n < index (n + 1) ∧
          Fair.Segment (sp := source) run true (index n) (matched.pool n)
            (index (n + 1)) (matched.pool (n + 1)) (matched.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.match_rounds compat held run fair

/-- Combine the finite and fair consequences for the same related physical pools. -/
theorem adequacy (compat : Compatible slots)
    {r : Nat → Nat} {t s : Example18.Pool} (held : Related slots r t s) :
    Adequacy target source observe t s := by
  refine ⟨target_safe compat held, fun run found => match_return compat held run found, ?_⟩
  rintro ⟨run, fair⟩
  obtain ⟨source, fairS, _⟩ := match_rounds compat held run fair
  exact ⟨source, fairS⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
