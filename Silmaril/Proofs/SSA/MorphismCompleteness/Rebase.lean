module

public import Silmaril.SSA.MorphismCompleteness.Grades
import Silmaril.SSA.Krishnaswami.Conc.MetaTag.Thms

/-!
# Independence of control proofs from the designated identity grade

New results on Neel Krishnaswami's C3, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Grades.Proofs

open _root_.SSA Ref
open AssertionCompleteness (Interpretation ControlEq)
open AssertionFlowcharts.Partial (language)
open AssertionFlowcharts.Nested (PureEffects)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {sg : Specs I} {e : EffAlg I}
    {Γ : Ctx S} {l : S.LTy} {m : Mode} {L : LTyR I Γ l}

/-- At an inconsistent precondition any grade can be obtained, even
without an order law. A pure silent back edge supplies the grade. -/
theorem bot_grade (r : RTm I Γ l .reg) (ε : e.E Γ) :
    Der sg e (.reg m L r .bot ε) := by
  let U : LTyR I Γ (.arr .unit) := .arr .unit .top .one
  have b : Der sg e (.lab .part L (.fix .stoup (.snd .stoup)) U) := .fix .stoup (.snd .stoup)
  exact Der.eqEffectReg .bot (.botEq _ _) ((b.app .unit (Fx.one_le _)).conseq (fun _ _ h => h.elim))

/-- A pure term of empty type precludes every environment. -/
theorem abort_grade (v : Tm S .pure Γ .zero) (P : Assn I Γ) (ε : e.E Γ) :
    Der sg e (.reg m L (.abort v) P ε) := by
  exact (bot_grade (.abort v) ε).conseq (fun γ => PEmpty.elim (I.val v γ))

variable {g : ∀ Γ, e.E Γ} {j : Judg I (rebase e g)}

/-- Transport every original derivation, including its precise mode
and grade. No soundness assumptions on the model or table are needed. -/
theorem restore_der (h : Der sg (rebase e g) j) : Der sg e (restore e g j) := by
  induction h
  case bot => exact bot_grade _ _
  case abort => exact abort_grade _ _ _
  all_goals simp only [restore] at *
  all_goals rule_by_tag SSA.Ref.Der <;> assumption

private theorem lab {k} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (d : Der sg (rebase e g) (.lab m L t M)) : Der sg e (.lab m L t M) := restore_der d

private theorem reg {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : e.E Γ}
    (d : Der sg (rebase e g) (.reg m L r P ε)) : Der sg e (.reg m L r P ε) := restore_der d


/-- No change to the set of permitted equational rules is required. -/
theorem restore_control {d : Der sg (rebase e g) j} (h : ControlEq d) :
    ControlEq (restore_der d) := by
  induction h <;> rule_by_tag Silmaril.SSA.AssertionCompleteness.ControlEq <;>
    first
    | assumption
    | apply lab (g := g); assumption
    | apply reg (g := g); assumption

/-- The same control proofs exist in both directions, including at a
fixed contract and for arbitrary intermediate ghost code. -/
theorem control_iff {r s : RTm I Γ l .reg} {P : Assn I Γ} :
    AssertionFlowcharts.PureLoop.Control sg (rebase e g) L r s P ↔
      AssertionFlowcharts.PureLoop.Control sg e L r s P := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨restore_der d, restore_control h⟩
  · rintro ⟨d, h⟩
    let old := fun Γ => e.one (Γ := Γ)
    exact ⟨restore_der (e := rebase e g) (g := old) d, restore_control (e := rebase e g) (g := old) h⟩

/-- Independence holds in the existing C3 formulation for *any*
common language and model class. -/
theorem C3_iff {K : Type*} {V : K → Interpretation S} (A : AssertionCompleteness.Language V)
    (i : K) (sp : Specs (V i).model) (eff : EffAlg (V i).model) (pure : ∀ Γ, eff.E Γ) :
    A.C3 i sp (rebase eff pure) ↔ A.C3 i sp eff := by
  constructor
  · exact fun h Γ l L r s P hr hs v => control_iff.mp (h Γ l L r s P hr hs v)
  · exact fun h Γ l L r s P hr hs v => control_iff.mpr (h Γ l L r s P hr hs v)

/-- All-partial C3 requires no identity law on the designated grade
when another coherent family of pure grades exists. -/
theorem partial_C3 (i : Interpretation S) (sp : Specs i.model) {eff : EffAlg i.model}
    (pure : ∀ Γ, eff.E Γ) (h : PureEffects (rebase eff pure)) :
    (language S).C3 i sp eff := by
  exact (C3_iff (language S) i sp eff pure).mp (AssertionFlowcharts.Nested.C3 i sp h)

/-- Concrete test of the unchanged C3 proposition. Its conclusion holds
although every identity predicate fails in every context. -/
theorem weakIdentity_C3 (i : Interpretation S) (sp : Specs i.model) :
    (language S).C3 i sp (weakIdentity i.model) ∧
      ∀ Γ π, ¬ (weakIdentity i.model).pred π ((weakIdentity i.model).one (Γ := Γ)) := by
  exact ⟨(C3_iff (language S) i sp _ _).mpr (AssertionFlowcharts.Nested.observation_C3 i sp),
    fun _ _ => id⟩

/-- Even simultaneous violation of the predicate, weakening and join
laws for the designated identity does not refute all-partial C3. -/
theorem sparse_C3 (i : Interpretation S) (sp : Specs i.model) :
    (language S).C3 i sp (sparse i.model) := by
  apply partial_C3 i sp (fun _ => True)
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem sparse_failures (I : Model N S W) (Γ : Ctx S) (A : S.Ty) (P : Assn I Γ) :
    let e := sparse I
    e.fx (e.one (Γ := Γ)) ≠ Fx.one ∧ e.wk (Γ := Γ) (A := A) e.one ≠ e.one ∧
      ¬ e.le P (e.join e.one e.one) e.one := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => h.2⟩
  · exact (congrArg Fx.det h).mpr trivial
  · exact h.mp trivial

/-- For this algebra there is no choice of identity to which the
sufficient criterion can apply. This alone does not decide C3. -/
theorem blind_no_pure (I : Model N S W) (g : ∀ Γ, (blind I).E Γ) :
    ¬ PureEffects (rebase (blind I) g) := by
  intro h
  exact (congrArg Fx.det (h.one [])).mpr trivial

end Silmaril.SSA.MorphismCompleteness.Grades.Proofs
