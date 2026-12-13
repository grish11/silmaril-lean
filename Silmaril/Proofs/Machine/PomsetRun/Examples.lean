module

import Silmaril.Machine.PomsetRun.Thms

/-! # Prefix and visibility counterexamples -/

namespace Silmaril.Machine.PomsetRun

open Semantics

private abbrev chain := Pomset.ofStream (fun _ => ())

private def silent : Model Unit Unit Unit Unit :=
  ⟨⟨fun _ _ _ => True⟩, id, fun _ => []⟩

-- A genuinely infinite ordered execution with no visible events.
private theorem loop : OmegaRun silent chain Equiv.ulift.symm (fun _ => ()) (fun _ => ()) :=
  ⟨fun _ _ h => h, fun _ => rfl, fun _ => trivial⟩

example (n : ℕ) :
    PrefixAccepts silent chain () [] () ∧ Trace.Diverges (observedStep silent) () := by
  refine ⟨?_, loop.diverges⟩
  have out : (List.ofFn (fun _ : Fin n => ())).flatMap silent.emit = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simpa only [out] using loop.prefixAccepts n

-- A silent first step followed by two outputs per step.
private def batches : Model Nat Nat Unit Nat :=
  ⟨⟨fun s a t => a = s ∧ t = s + 1⟩, fun _ => (), fun i => if i = 0 then [] else [i, i]⟩

private theorem ticks : OmegaRun batches chain Equiv.ulift.symm id id :=
  ⟨fun _ _ h => h, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

example : ticks.toInfRuns.events 0 = [] ∧ ticks.toInfRuns.states 1 = 1 ∧
    ticks.toInfRuns.prefixEvents 3 = [1, 1, 2, 2] := ⟨rfl, rfl, rfl⟩

example (n : Nat) : PrefixAccepts batches chain 0 (ticks.toInfRuns.prefixEvents n) n := by
  rw [ticks.toInfRuns_prefixEvents]
  exact ticks.prefixAccepts n

-- The first transition chooses a finite budget. Every further transition
-- consumes one unit. All actions have the same visible label.
private def budget : Model (Option ℕ) Unit Unit Unit :=
  ⟨⟨fun s _ t => ∃ k, (s = none ∨ s = some (k + 1)) ∧ t = some k⟩, id, fun a => [a]⟩

private theorem spend (as : List Unit) :
    budget.lts.MTr (some as.length) as (some 0) := by
  induction as with
  | nil => exact .refl
  | cons _ rest ih => exact .stepL ⟨rest.length, .inr rfl, rfl⟩ ih

private theorem choose_budget (as : List Unit) : ∃ t, budget.lts.MTr none as t := by
  cases as with
  | nil => exact ⟨_, .refl⟩
  | cons _ rest => exact ⟨_, .stepL ⟨_, .inl rfl, rfl⟩ (spend rest)⟩

private theorem stops (k : ℕ) : ¬ Trace.Diverges (observedStep budget) (some k) := by
  induction k with
  | zero =>
    intro h
    obtain ⟨_, ⟨_, _, ⟨i, impossible, _⟩, _⟩, _⟩ := InfiniteTrace.unfold h
    simp at impossible
  | succ k ih =>
    intro h
    obtain ⟨_, ⟨_, _, ⟨i, eq, rfl⟩, _⟩, tail⟩ := InfiniteTrace.unfold h
    have : k = i := by simpa using eq
    exact ih (this.symm ▸ tail)

-- Even the prescribed nested initial segments of one chain all run from
-- the same state, with matching visible words. There is no infinite path.
example :
    (∀ n, ∃ (D : chain.FinitePrefix) (t : Option ℕ),
      D.events = {a | a.down < n} ∧
      Accepts budget D.toPomset none (List.ofFn (fun _ : Fin n => ())) t) ∧
    ¬ Trace.Diverges (observedStep budget) none := by
  constructor
  · intro n
    obtain ⟨D, hd, lin, _⟩ := loop.initial n
    obtain ⟨t, run⟩ := choose_budget (List.ofFn (fun _ : Fin n => ()))
    exact ⟨D, t, hd, _, ⟨lin, run⟩, List.flatMap_singleton' _⟩
  · intro h
    obtain ⟨_, ⟨_, _, ⟨k, _, rfl⟩, _⟩, tail⟩ := InfiniteTrace.unfold h
    exact stops k tail

end Silmaril.Machine.PomsetRun
