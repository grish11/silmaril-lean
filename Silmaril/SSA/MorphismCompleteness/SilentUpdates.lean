module

public import Silmaril.SSA.MorphismCompleteness.Update
import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Thms

import Silmaril.Proofs.SSA.MorphismCompleteness.SilentUpdates

/-!
# Silent iteration with arbitrary pure updates

New proofs for Neel Krishnaswami's C3. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Grades

open _root_.SSA Ref
open AssertionCompleteness (realize ControlEq)
open AssertionFlowcharts.PureLoop (Control)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}
    (f : Tm S .pure (A :: Γ) A) (v : Tm S .pure Γ A)

/-- All rounds silently return to the recursive label. Least iteration
diverges even if the orbit has infinitely many distinct payloads. -/
theorem update_den (γ : I.env Γ) : (realize I (update (l := l) f v)).den γ = ⊥ :=
  Proofs.update_den f v γ

/-- The exact universal premise of all-partial C3. -/
theorem update_valid (i : AssertionCompleteness.Interpretation S) :
    (AssertionFlowcharts.Partial.language S).Valid i () (update (l := l) f v) (loop .unit) () :=
  Proofs.update_valid f v i

variable (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l) (P : Assn I Γ)

/-- Independent typing with any grade. No action or ghost step is needed. -/
theorem update_typed (δ : e.E Γ) :
    Der sg e (.reg .part L (realize I (update f v)) P δ) :=
  Proofs.update_typed f v sg e L P δ

/-- One deterministic grade at the loop argument context suffices.
No nonblocking or read-only region grades are needed. -/
theorem update_control {δ : e.E (A :: Γ)} (det : e.pred .det δ) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P :=
  Proofs.update_control f v sg e L P det

/-- The payload need only be fixed on the admitted inputs. No
predicate on any region grade is needed for this use of congruence. -/
theorem fixed_control (ok : P.Entails ((Assn.eq f (.var .z)).subst v)) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P :=
  Proofs.fixed_control f v sg e L P ok

/-- One unfolding changes only the starting payload. -/
theorem update_step :
    Control sg e L (realize I (update f v)) (realize I (update f (f.subst₁ v))) P :=
  Proofs.update_step f v sg e L P

/-- A finite bound on the time to reach a fixed point gives a proof
for every bare algebra, including `blind`. The program still diverges. -/
theorem stable_control (n : ℕ) (ok : P.Entails ((Assn.eq f (.var .z)).subst (after f v n))) :
    Control sg e L (realize I (update f v)) (realize I (loop .unit)) P :=
  Proofs.stable_control f v sg e L P n ok

end Silmaril.SSA.MorphismCompleteness.Grades
