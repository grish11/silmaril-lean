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
    (accepting : NP encoding language) :
    ∃ cap : PolynomialClock, ∃ verified : Language,
      HasTimeDecider .polynomial encoding verified ∧
      ∀ n, language n ↔ ∃ certificate,
        encoding.size (Nat.pair n certificate) ≤ cap.budget (encoding.size n) ∧
        verified (Nat.pair n certificate) := by
  obtain ⟨verifier, cap, specification⟩ := accepting
  exact ⟨cap, _, boundedVerifier verifier cap, specification⟩

end Silmaril.Proofs.Computability.Complexity
