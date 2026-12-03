module

public import Silmaril.Computability.Complexity.Defs
public import Silmaril.Computability.CappedSpace.Thms
public import Silmaril.Computability.UniformHaltingClock.Thms

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.CappedSpace

theorem p_subset_exptime {encoding : InputEncoding} {language : Language}
    (p : P encoding language) : EXPTIME encoding language := by
  obtain ⟨program, clock, correct⟩ := p
  refine ⟨program, clock, fun n => ?_⟩
  obtain ⟨result, steps, returns, bound, specification⟩ := correct n
  refine ⟨result, steps, returns, bound.trans ?_, specification⟩
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem coNP_def (encoding : InputEncoding) (language : Language) :
    coNP encoding language ↔ NP encoding (fun n => ¬ language n) := Iff.rfl

theorem np_total_subset_np {encoding : InputEncoding} {language : Language}
    (total : NP_total encoding language) : NP encoding language := by
  obtain ⟨verifier, clock, verified, total, specification⟩ := total
  refine ⟨verifier, clock, fun n => ?_⟩
  constructor
  · intro member
    obtain ⟨certificate, size, valid⟩ := (specification n).mp member
    obtain ⟨result, steps, returns, within, result_spec⟩ := total (Nat.pair n certificate)
    have result_true : result = true := result_spec.mpr valid
    refine ⟨certificate, size, steps, ?_, within⟩
    simpa [result_true] using returns
  · rintro ⟨certificate, size, steps, returns, within⟩
    apply (specification n).mpr
    obtain ⟨result, _, totalReturns, _, result_spec⟩ := total (Nat.pair n certificate)
    have result_true : result = true :=
      (Program.Returns.result_unique returns totalReturns).symm
    exact ⟨certificate, size, result_spec.mp result_true⟩

theorem SpaceDecider.decide_correct {encoding : InputEncoding} {language : Language}
    (decider : SpaceDecider encoding language) (n : Nat) :
    decider.machine.decide (decider.clock.budget (encoding.size n)) (decider.count n)
        (decider.initial n) = true ↔ language n := by
  rw [Machine.decide_eq_true_iff (decider.capBound n)]
  constructor
  · rintro ⟨length, final, run⟩
    exact (decider.correct n length final run.1 run.2.1).mp run.2.2
  · intro languageN
    obtain ⟨length, final, run, halted⟩ := decider.total n
    refine ⟨length, final, ?_⟩
    exact ⟨run, halted, (decider.correct n length final run halted).mpr languageN⟩

private def complementMachine {Config : Type} (machine : Machine Config) : Machine Config where
  step := machine.step
  accept config := !machine.accept config
  space := machine.space

private theorem complement_acceptingRun_iff {Config : Type} (machine : Machine Config)
    {cap length : Nat} {source final : Config} :
    (complementMachine machine).AcceptingRun cap length source final ↔
      machine.RespectsCap cap length source final ∧
        machine.step final = none ∧ machine.accept final = false := by
  constructor
  · rintro ⟨run, halted, accepted⟩
    refine ⟨?_, halted, ?_⟩
    · cases machine
      exact run
    · cases h : machine.accept final <;> simp [complementMachine, h] at accepted ⊢
  · rintro ⟨run, halted, rejected⟩
    refine ⟨?_, halted, ?_⟩
    · cases machine
      exact run
    · cases h : machine.accept final
      · simp [complementMachine, h]
      · simp [h] at rejected

theorem pspace_complement {encoding : InputEncoding} {language : Language}
    (space : PSPACE encoding language) : PSPACE encoding (fun n => ¬ language n) := by
  obtain ⟨decider⟩ := space
  let machine' := complementMachine decider.machine
  let result : SpaceDecider encoding (fun n => ¬ language n) :=
    { Config := decider.Config
      machine := machine'
      initial := decider.initial
      clock := decider.clock
      count := decider.count
      capBound := fun n => decider.capBound n
      total := fun n => by
        obtain ⟨length, final, run, halted⟩ := decider.total n
        exact ⟨length, final, run, halted⟩
      correct := fun n length final run halted => by
        have original := decider.correct n length final run halted
        change (!decider.machine.accept final = true ↔ ¬ language n)
        cases h : decider.machine.accept final
        · simpa [h] using original
        · have member : language n := original.mp h
          simp [member] }
  exact ⟨result⟩

end Silmaril.Computability.Complexity
