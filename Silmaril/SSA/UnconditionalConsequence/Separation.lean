module

public import Silmaril.SSA.UnconditionalConsequence.Countdown
import Silmaril.Proofs.SSA.UnconditionalConsequence.Count

/-! # Premise-free SSA validity on Set separates monadic and categorical models -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u

namespace Countdown

theorem fast_iff (d : Input.{u}) (i : ℕ) : fastCost d .unit i ↔ i = d.2.down :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.fast_iff d i

theorem slow_iff (d : Input.{u}) (i : ℕ) :
    slowCost d .unit i ↔ i + 1 = (d.2.down + 1) * (d.2.down + 1) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.slow_iff d i

theorem improves : Cost.Covers slowCost.{u} fastCost :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.improves

theorem no_bound : ¬ Cost.Covers fastCost.{u} slowCost :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.no_bound

end Countdown

namespace Rescan

open Countdown

theorem witness_fails : ¬ categorical.{u}.Sat witness rewrite := by
  rw [witness, sat_iff, eval_slow, eval_fast]
  exact fun h => no_bound (Hom.mk_eq.mp h).2

theorem categorical_not_valid : ¬ categorical.{u}.Entails ∅ rewrite :=
  fun h => witness_fails (h witness (fun _ e => e.elim))

/-- Same signature, sort quantifiers and Set base. The left side
uses all strong Elgot monads, the right all indexed Elgot Freyd models. -/
theorem separation : monadic.{u}.Entails ∅ rewrite ∧ ¬ categorical.{u}.Entails ∅ rewrite :=
  ⟨monadic_valid, categorical_not_valid⟩

theorem not_representable : ¬ Representable model.{u}.toIndexedFreyd :=
  fun r => witness_fails (represented interpretation r.choose)

end Rescan

end Silmaril.SSA.UnconditionalConsequence
