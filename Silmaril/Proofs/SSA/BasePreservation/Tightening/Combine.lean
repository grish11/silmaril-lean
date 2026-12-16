module

public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Actions
public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Loops

/-! A regular derivation and a backward check can discharge both exit
promises in the original mode. See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

def BothReg (μ : Mode) (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg)
    (P : Assn (model N) Γ) :=
  ∀ B (X : LTyR (model N) Γ l) (Q : Assn (model N) Γ), Q.Entails P →
    Q.Entails (entry X B r) → Core (.reg μ (mix L X) r Q Fx.none)

def Both : Judg (model N) (HeapTypicality.effects N) → Prop
  | .reg m L r P _ => real r → BothReg m L r P
  | .lab m L t M => real t → BothLab m L t M
  | .eqReg .. | .eqLab .. => True

theorem drop {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}
    {P : Assn (model N) Γ} {ε : Fx} (h : Core (.reg μ L r P ε)) :
    Core (.reg μ L r P Fx.none) :=
  .subEffectReg (by decide) h (Fx.le_none _)

private theorem wk_at_env (X : LTyR (model N) Γ l) (δ : (model N).env (A :: Γ)) :
    X.wk.at δ = X.at δ.1 :=
  funext (X.at_wk δ)

private theorem act {L : LTyR (model N) Γ l} {f : sig.EOp} (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ ((specs N).sp f).G) (F : Assn (model N) Γ)
    {r : RTm (model N) (sig.etrg f :: Γ) l .reg} {U : Assn (model N) (sig.etrg f :: Γ)}
    (hr : BothReg μ L.wk r U)
    (usePost : ∀ δ h, h ∈ ((((specs N).sp f).postAt v e).star F.wk).sat δ →
      ((specs N).fresh f → h ∈ (Assn.fresh (I := model N)).sat δ) → h ∈ U.sat δ) :
    BothReg μ L (.op f v r) ((((specs N).sp f).preAt v e).star F) := by
  intro B X Q hp hw
  let C := entry X.wk B r
  have d := hr B X.wk (U.and C) (fun _ _ h => h.1) (fun _ _ h => h.2)
  rw [mix_wk] at d
  refine synchronize (B := B) v e F C d (fun δ h p f q => ⟨usePost δ h p f, q⟩) hp ?_
  intro γ
  simp only [C, entry, wk_at_env]
  exact hw γ

private theorem mix_seq (L X : LTyR (model N) Γ l) (φ : Fx) :
    mix (L.seq φ) X = mix L X := by
  induction L <;> cases X <;> simp_all [mix, LTyR.seq]

theorem both {j : Judg (model N) (HeapTypicality.effects N)} (h : Core j) : Both j := by
  have d := noFrame (heap_frame N) h
  clear h
  induction d with
  | stoup =>
    intro _ B X Y hy
    exact .subLab (by decide) (.stoup (by decide)) (mix_right _ X Y hy)
  | top => exact fun _ B X Y _ => by cases Y; exact .top (by decide)
  | @fst _ _ _ _ _ _ _ M₁ M₂ t _ ih =>
    intro a B X Y hy
    obtain ⟨U, hu⟩ := label X B t
    cases U with
    | prod U V =>
      exact .subLab (by decide) (.fst (by decide) (ih a B X _ fun γ => (hu γ).le))
        (mix_right M₁ U Y fun γ x => (hy γ x).trans ((hu γ).ge (.inl x)))
  | @snd _ _ _ _ _ _ _ M₁ M₂ t _ ih =>
    intro a B X Y hy
    obtain ⟨U, hu⟩ := label X B t
    cases U with
    | prod U V =>
      exact .subLab (by decide) (.snd (by decide) (ih a B X _ fun γ => (hu γ).le))
        (mix_right M₂ V Y fun γ x => (hy γ x).trans ((hu γ).ge (.inr x)))
  | pair _ _ _ ih ik =>
    intro a B X Y hy
    cases Y with
    | prod U V =>
      exact .pair (by decide) (ih a.1 B X U fun γ x => hy γ (.inl x))
        (ik a.2 B X V fun γ x => hy γ (.inr x))
  | @lam _ _ _ _ _ _ P _ _ _ ih =>
    intro a B X Y hy
    cases Y with
    | arr _ Q _ =>
      have d := ih a B X.wk (P.and Q) (fun _ _ h => h.1) (by
        rintro ⟨γ, x⟩ w hw
        simp only [entry, wk_at_env]
        exact hy γ x hw.2)
      rw [mix_wk] at d
      exact .lam (by decide) d
  | fix _ _ _ ih ik => exact fun a => loop (ih a.1) (ik a.2)
  | fixTotal _ ρ hρ wf _ _ ih ik => exact fun a => loop_total ρ hρ wf (ih a.1) (ik (real_wk a.2))
  | @sletLab _ _ _ _ _ _ _ _ _ t _ _ _ ih ik =>
    intro a B X Y hy
    obtain ⟨V, hv⟩ := label X B t
    exact .sletLab (by decide) (ih a.1 B X V fun γ => (hv γ).le)
      (ik a.2 B V Y fun γ => by rw [hv]; exact hy γ)
  | @sletReg _ _ _ _ _ _ _ _ t _ _ _ _ ih ik =>
    intro a B X Q hp hw
    obtain ⟨V, hv⟩ := label X B t
    exact .sletReg (by decide) (ih a.1 B X V fun γ => (hv γ).le)
      (ik a.2 B V Q hp fun γ => by simp only [entry, hv]; exact hw γ)
  | @app _ _ _ _ _ _ _ _ t _ _ v _ ih =>
    intro a B X Q hp hw
    obtain ⟨V, hv⟩ := label X B t
    cases V with
    | arr _ Y _ =>
      exact .conseq (by decide) (.app (by decide) (ih a B X _ fun γ => (hv γ).le) v (Fx.le_none _))
        (fun γ w h => ⟨hp γ h, (hv γ).ge _ (hw γ h)⟩)
  | op _ v e _ ih => exact fun a => act v e _ (ih a) (fun _ _ p _ => p)
  | opFresh _ v e hf _ ih => exact fun a => act v e _ (ih a) (fun _ _ p f => ⟨p, f hf⟩)
  | let_ _ _ ih =>
    intro a B X Q hp hw
    apply On.let_ (by decide)
    rw [← mix_wk]
    refine ih a B _ _ (fun δ _ h => ⟨hp δ.1 h.1, h.2⟩) ?_
    rintro ⟨γ, x⟩ w ⟨hx, he⟩
    change x = _ at he
    simp only [entry, wk_at_env, he]
    exact hw γ hx
  | letpair _ _ ih =>
    intro a B X Q hp hw
    apply On.letpair (by decide)
    rw [← mix_wk, ← mix_wk]
    refine ih a B _ _ (fun δ _ h => ⟨hp δ.1.1 h.1, h.2⟩) ?_
    rintro ⟨⟨γ, x⟩, y⟩ w ⟨hx, he⟩
    change _ = (x, y) at he
    simpa only [entry, wp, wk_at_env, he] using hw γ hx
  | case _ _ _ ih ik =>
    intro a B X Q hp hw
    refine drop (.case (ε := Fx.none) (ε' := Fx.none) (by decide) ?_ ?_)
    · rw [← mix_wk]
      refine ih a.1 B _ _ (fun δ _ h => ⟨hp δ.1 h.1, h.2⟩) ?_
      rintro ⟨γ, x⟩ w ⟨hx, he⟩
      change _ = Sum.inl x at he
      simpa only [entry, wp, wk_at_env, he, Sum.elim_inl] using hw γ hx
    · rw [← mix_wk]
      refine ik a.2 B _ _ (fun δ _ h => ⟨hp δ.1 h.1, h.2⟩) ?_
      rintro ⟨γ, x⟩ w ⟨hx, he⟩
      change _ = Sum.inr x at he
      simpa only [entry, wp, wk_at_env, he, Sum.elim_inr] using hw γ hx
  | abort _ v => exact fun _ _ _ _ _ _ => drop (.abort (by decide) v)
  | bot => exact fun _ _ _ _ hp _ => .conseq (by decide) (drop (.bot (by decide))) hp
  | subEffectReg _ _ _ ih => exact ih
  | forgetLab _ _ ih => exact fun a B X Y hy => .forgetLab (by decide) (ih a B X Y hy)
  | forgetReg _ _ ih => exact fun a B X Q hp hw => .forgetReg (by decide) (ih a B X Q hp hw)
  | thenLab _ _ _ ih | thenReg _ _ _ ih => simpa only [Both, BothReg, BothLab, mix_seq] using ih
  | conseq _ _ he ih => exact fun a B X Q hp => ih a B X Q (fun γ => (hp γ).trans (he γ))
  | narrowReg _ _ he ih =>
    exact fun a B X Q hp hw => .narrowReg (by decide) (ih a B X Q hp hw) (mix_mono _ X he.sound.1)
  | narrowLab _ _ he ih =>
    exact fun a B X Y hy => .narrowLab (by decide) (ih a B X Y hy) (mix_mono _ X he.sound.1)
  | subLab _ _ he ih =>
    exact fun a B X Y hy => .subLab (by decide) (ih a B X Y hy) (mix_mono _ Y he.sound.1)
  | meet _ _ _ ih ik =>
    intro a B X Y hy
    refine .subLab (by decide) (.meet (by decide) (ih a B X Y hy) (ik a B X Y hy)) (sub_mix _ _ ?_)
    intro γ x
    simp only [mix_at, LTyR.at_meet]
    exact fun _ h => h.1.elim (fun p => .inl ⟨p, h.2⟩) (fun p => .inr ⟨p, h.2⟩)
  | @or _ _ _ _ _ P P' _ _ _ _ ih ik =>
    intro a B X Q hp hw
    refine .conseq (by decide) (.or (by decide)
      (ih a B X (P.and Q) (fun _ _ h => h.1) (fun γ _ h => hw γ h.2))
      (ik a B X (P'.and Q) (fun _ _ h => h.1) (fun γ _ h => hw γ h.2))) ?_
    exact fun γ _ h => (hp γ h).elim (fun p => .inl ⟨p, h⟩) (fun p => .inr ⟨p, h⟩)
  | exLab _ _ ih =>
    intro a B X Y hy
    have d := ih (real_wk a) B X.wk Y.wk (lab_wk _ _ hy)
    rw [mix_wk] at d
    exact .subLab (by decide) (.exLab (by decide) d) (ex_mix _ _)
  | @exReg _ _ _ _ _ _ P _ _ _ ih =>
    intro a B X Q hp hw
    have d := ih (real_wk a) B X.wk (P.and Q.wk) (fun _ _ h => h.1) (by
      rintro ⟨γ, x⟩ w h
      simp only [entry, wk_at_env, RTm.wk, wp_ren]
      rw [Model.renEnv_wk]
      exact hw γ h.2)
    rw [mix_wk] at d
    refine .conseq (by decide) (.exReg (by decide) d) ?_
    intro γ w h
    obtain ⟨x, hx⟩ := hp γ h
    exact ⟨x, hx, h⟩
  | roInv c => exact (c.1.1.1 rfl).elim
  | eqEffectReg c => exact (c.1.1.2.1 rfl).elim
  | eqEffectLab c => exact (c.1.1.2.2 rfl).elim
  | frameReg c => exact (c.2.1 rfl).elim
  | frameLab c => exact (c.2.2.1 rfl).elim
  | _ => first | exact trivial | exact fun a => False.elim a

end SSA.BasePreservation.Tightening.Proofs
