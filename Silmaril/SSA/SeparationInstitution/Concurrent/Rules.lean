module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Correspondence
public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami.Conc.ThreadTot.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Step.Thms
public import Silmaril.SSA.Krishnaswami.Conc.StepTot.Thms

/-!
# Ownership rules in the interpreted rooms

Statements adapted from Neel Krishnaswami's `Conc/Thread`, `Conc/ThreadTot`,
`Conc/Step` and `Conc/StepTot`. Each proof transports a native semantic
rule across the correspondence at every premise and at the conclusion.
See `NOTICES/KrishnaswamiSSA` for attribution and revision.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  (hw : NomSepAlg.W1 𝔸 W)
include hw

theorem fork_part {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : Region .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : Region .part L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    Region .part L (.fork P Q c r) (P.assn.star F) :=
  region_part.mpr (CValidReg.fork hw hP (region_part.mp hc) (region_part.mp hr))

theorem fork_tot {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Region .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : Region .tot L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    Region .tot L (.fork P Q c r) (P.assn.star F) :=
  region_tot.mpr (CValidRegT.fork hw hP hH (region_tot.mp hc) (region_tot.mp hr))

theorem join_part {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (hr : Region .part L r (Q.assn.star F)) :
    Region .part L (.join v r) ((handle v Q).star F) :=
  region_part.mpr (CValidReg.join hw (region_part.mp hr))

theorem join_tot {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} (hb : Below Q.lv m₀ O₀)
    (hr : Region .tot L r (((obsA T Γ m₀ O₀).star Q.assn).star F)) :
    Region .tot L (.join v r) (((obsA T Γ m₀ O₀).star (handle v Q)).star F) :=
  region_tot.mpr (CValidRegT.join hw hb (region_tot.mp hr))

theorem detach {μ : Mode} {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : Region μ L r F) :
    Region μ L (.detach v r) ((handle v Q).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.detach hw he (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.detach hw he (region_tot.mp hr))

theorem newlock_part {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : Region .part L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    Region .part L (.newlock R r) (R.assn.star F) :=
  region_part.mpr (CValidReg.newlock hw hR (region_part.mp hr))

theorem newlock_tot {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : Region .tot L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    Region .tot L (.newlock R r) (R.assn.star F) :=
  region_tot.mpr (CValidRegT.newlock hw hR hH (region_tot.mp hr))

theorem acquire_part {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : Region .part L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v R)).star F)) :
    Region .part L (.acquire v r) (((obsA T Γ m O).star (lockA x hx hx' v R)).star F) :=
  region_part.mpr (CValidReg.acquire hw (region_part.mp hr))

theorem acquire_tot {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hb : Below R.lv m₀ O₀)
    (hr : Region .tot L r ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star
      (heldA x hx hx' v R)).star F)) :
    Region .tot L (.acquire v r) (((obsA T Γ m₀ O₀).star (lockA x hx hx' v R)).star F) :=
  region_tot.mpr (CValidRegT.acquire hw hb (region_tot.mp hr))

theorem release_part {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : Region .part L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v R)).star F)) :
    Region .part L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v R)).star F) :=
  region_part.mpr (CValidReg.release hw (region_part.mp hr))

theorem release_tot {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : Region .tot L r (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockA x hx hx' v R)).star F)) :
    Region .tot L (.release v r)
      ((((obsA T Γ m₀ O₀).star R.assn).star (heldA x hx hx' v R)).star F) :=
  region_tot.mpr (CValidRegT.release hw hH (region_tot.mp hr))

theorem destroy {μ : Mode} {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : Region μ L r (R.assn.star F)) :
    Region μ L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v R).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.destroy hw (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.destroy hw (region_tot.mp hr))

variable (he : I.mach.Equivariant)
include he

theorem new {μ : Mode} {P : CAssn T Γ} {r : CTm T (.base I.loc :: Γ) l .reg}
    (hr : Region μ L.wk r (P.wk.and Assn.fresh)) : Region μ L (.new r) P := by
  cases μ
  · exact region_part.mpr (CValidReg.new he hw (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.new he hw (region_tot.mp hr))

theorem op {μ : Mode} (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : Region μ L.wk r ((liftA T (sp.postAt v e)).star F.wk)) :
    Region μ L (.op f v r) ((liftA T (sp.preAt v e)).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.op he hw hI hL sp hsp v e (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.op he hw hI hL sp hsp v e (region_tot.mp hr))

theorem opFresh {μ : Mode} (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (hr : Region μ L.wk r (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    Region μ L (.op f v r) ((liftA T (sp.preAt v e)).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.opFresh he hw hI hL sp hsp v e (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.opFresh he hw hI hL sp hsp v e (region_tot.mp hr))

end Silmaril.SSA.SeparationInstitution.Concurrent
