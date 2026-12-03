module

public import Silmaril.Computability.Complexity.Thms

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

example {language : Language} (p : P .binary language) : EXPTIME .binary language :=
  p_subset_exptime p

example (language : Language) :
    coNP .binary language ↔ NP .binary (fun n => ¬ language n) :=
  coNP_def .binary language

example {language : Language} (total : NP_total .binary language) :
    NP .binary language :=
  np_total_subset_np total

example {language : Language} (accepting : NP .binary language) :
    ∃ cap : PolynomialClock, ∃ verified : Language,
      HasTimeDecider .polynomial .binary verified ∧
      ∀ n, language n ↔ ∃ certificate,
        InputEncoding.binary.size (Nat.pair n certificate) ≤
          cap.budget (InputEncoding.binary.size n) ∧
        verified (Nat.pair n certificate) :=
  np_has_total_certificate_checker accepting

example {language : Language} (space : PSPACE .binary language) :
    PSPACE .binary (fun n => ¬ language n) :=
  pspace_complement space

end Silmaril.Computability.Complexity
