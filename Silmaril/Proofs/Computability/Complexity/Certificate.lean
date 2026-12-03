module

public import Silmaril.Computability.Complexity.Defs
import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Thms

public section

namespace Silmaril.Proofs.Computability.Complexity

open Silmaril.Computability
open Silmaril.Computability.Complexity
open Silmaril.Computability.UniformHaltingClock

theorem boundedVerifier {encoding : InputEncoding} (verifier : Program) (deadline : PolynomialClock) :
    HasTimeDecider .polynomial encoding (fun m =>
      ∃ steps, verifier.Returns encoding m true steps ∧ steps ≤ deadline.budget (encoding.size m)) := by
  let compiled := PolynomialTally.compiler encoding verifier.acceptOnly deadline
  obtain ⟨runtime, runs⟩ := compiled.returns
  refine ⟨compiled.decider, runtime, fun m => ?_⟩
  obtain ⟨result, steps, returns, time, correct⟩ := runs m
  exact ⟨result, steps, returns, time, correct.trans
    (exists_congr fun steps => and_congr_left' (verifier.firstHalt_acceptOnly encoding m steps))⟩

theorem npHasTotalCertificateChecker {encoding : InputEncoding} {language : Language}
    (accepting : NP encoding language) : HasTotalPolynomialVerifier encoding language := by
  obtain ⟨verifier, cap, deadline, specification⟩ := accepting
  exact ⟨cap, _, boundedVerifier verifier deadline, specification⟩

theorem npOfTotalPolynomialVerifier {encoding : InputEncoding} {language : Language}
    (total : HasTotalPolynomialVerifier encoding language) : NP encoding language := by
  obtain ⟨cap, verified, ⟨verifier, runtime, runs⟩, specification⟩ := total
  refine ⟨verifier, cap, runtime, fun n => (specification n).trans ?_⟩
  refine exists_congr fun certificate => and_congr_right' ?_
  obtain ⟨result, steps, returns, within, correct⟩ := runs (Nat.pair n certificate)
  constructor
  · intro valid
    exact ⟨steps, (correct.mpr valid) ▸ returns, within⟩
  · rintro ⟨_, accepts, _⟩
    exact correct.mp (Program.Returns.result_unique returns accepts)

end Silmaril.Proofs.Computability.Complexity
