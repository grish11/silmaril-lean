module

public import Silmaril.SSA.UnconditionalConsequence.Rewrite
import Silmaril.Proofs.SSA.UnconditionalConsequence.Evaluation
import Silmaril.Proofs.SSA.UnconditionalConsequence.Terminating
import Silmaril.Proofs.SSA.UnconditionalConsequence.Divergence
import Silmaril.Proofs.SSA.UnconditionalConsequence.Pointwise

/-! # Unconditional monadic validity, with no termination assumption -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u

namespace Scan

variable {D A B : Type u} (K : IndexedElgotFreyd.{u} (Type u)) (start : D → A) (δ : A → B ⊕ A)

theorem exits_pure (d : D) {a : A} {b : B} (e : Exits δ a b) :
    point K (d,a) (K.iter (body K δ)) = K.pure (↾fun _ => b) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.exits_pure K δ d e

/-- In case of divergence, sequencing any continuation with the
same result type leaves the computation at this input unchanged. -/
theorem absorb (d : D) (no : ¬ ∃ b, Exits δ (start d) b) (h : K.Hom (D × B) B) :
    point K d (K.bind (once K start δ) h) = point K d (once K start δ) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.absorb K start δ d no h

/-- Pointwise agreement holds even in nonrepresentable backgrounds. -/
theorem pointwise (d : D) : point K d (repeated K start δ) = point K d (once K start δ) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.pointwise K start δ d

theorem represented (r : Representation K.toIndexedFreyd) :
    repeated K start δ = once K start δ :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.represented K start δ r

end Scan

namespace Rescan

variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

theorem fast_eval :
    I.interp fast = Scan.once K (Prod.snd : I.ctx [number] → _) (transition I) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.scan_eval I .z

theorem slow_eval :
    I.interp slow = Scan.repeated K (Prod.snd : I.ctx [number] → _) (transition I) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.slow_eval I

theorem pointwise (d : I.ctx [number]) :
    Scan.point K d (I.interp slow) = Scan.point K d (I.interp fast) := by
  rw [slow_eval, fast_eval]
  exact Scan.pointwise K _ _ d

theorem represented (r : Representation K.toIndexedFreyd) : categorical.Sat ⟨K, I⟩ rewrite := by
  rw [sat_iff, slow_eval, fast_eval]
  exact Scan.represented K _ _ r

/-- Quantifies over every strong Elgot monad on Set and every
interpretation of the factorial signature, with zero premises. -/
theorem monadic_valid : monadic.{u}.Entails ∅ rewrite :=
  fun M _ => represented M.interp (ofMonad M.bg.down.toStrongMonad)

end Rescan

end Silmaril.SSA.UnconditionalConsequence
