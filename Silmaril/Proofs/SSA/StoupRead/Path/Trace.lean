module

public import Silmaril.SSA.StoupRead.Path.Defs

/-! # Necessary exit and ownership conditions, allowing all structural rules -/

public section

namespace Silmaril.SSA.StoupRead.Proofs

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}
variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

theorem follows_mono {t : CTm (Std.thr 𝔸) Γ l P} {a f w : PartOf 𝔸} (j : Join a f w)
    {γ : (Std.model 𝔸).env Γ} {x : Arg 𝔸 P} {E E' : (Std.model 𝔸).lab l → Prop}
    (h : Follows t γ x a E) (post : ∀ y, E y → E' y) : Follows t γ x w E' := by
  induction t <;> try trivial
  case stoup => exact post _ h
  case lam ih => exact ih h post
  case app ih => exact ih h post
  case op f _ _ ih =>
    cases f <;> try trivial
    obtain ⟨b, g, k, cont⟩ := h
    obtain ⟨gf, _, both⟩ := join_assoc k j
    exact ⟨b, gf, both, ih cont post⟩

theorem follows_ren (t : CTm (Std.thr 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (w : PartOf 𝔸)
    (E : (Std.model 𝔸).lab l → Prop) :
    Follows (t.ren ρ) δ x w E ↔ Follows t ((Std.model 𝔸).renEnv ρ δ) x w E := by
  induction t generalizing Δ <;> try rfl
  case lam ih => simp only [CTm.ren, Follows, ih, (Std.model 𝔸).renEnv_lift ρ δ]
  case app ih => simp only [CTm.ren, Follows, ih, Model.val_ren]
  case op f _ _ ih =>
    cases f <;> try rfl
    simp only [CTm.ren, Follows, ih, (Std.model 𝔸).renEnv_lift ρ δ, Model.val_ren]

theorem follows_wk (t : CTm (Std.thr 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (w : PartOf 𝔸)
    (E : (Std.model 𝔸).lab l → Prop) :
    Follows (t.wk (A := B)) (γ,b) x w E ↔ Follows t γ x w E := by
  rw [CTm.wk, follows_ren, Model.renEnv_wk]

private def LabReach (L : LTyR (Std.thr 𝔸).parts Γ l) (t : CTm (Std.thr 𝔸) Γ l (.lab k))
    (M : LTyR (Std.thr 𝔸).parts Γ k) : Prop :=
  ∀ γ x z, z ∈ M.at γ x → Follows t γ x z (fun y => z ∈ L.at γ y)

private def Trace : CJudg (Std.thr 𝔸) 𝓔 → Prop
  | .reg _ L r Q _ => Reaches L r Q
  | .lab _ L t M => LabReach L t M
  | .eqReg _ L r s Q => Reaches L r Q ∧ Reaches L s Q
  | .eqLab _ L t u M => LabReach L t M ∧ LabReach L u M

private theorem trace_op {f : Std.SEOp} {v : Tm Std.sig .pure Γ (Std.sig.esrc f)}
    {e : Tm Std.sig .pure Γ ((Std.specs 𝔸).sp f).G} {F : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ l} {r : CTm (Std.thr 𝔸) (Std.sig.etrg f :: Γ) l .reg}
    (ih : Reaches L.wk r ((liftA (Std.thr 𝔸) (((Std.specs 𝔸).sp f).postAt v e)).star F.wk)) :
    Reaches L (.op f v r) ((liftA (Std.thr 𝔸) (((Std.specs 𝔸).sp f).preAt v e)).star F) := by
  cases f <;> try exact fun _ _ _ => trivial
  rintro γ w ⟨p, q, hp, hq, j⟩
  have eq : p = stPart (Std.thr 𝔸)
      (Heap.single ((Std.model 𝔸).val v γ) ((Std.model 𝔸).val e γ)) :=
    Prod.ext (Prod.ext hp.1 hp.2.1) hp.2.2
  refine ⟨(Std.model 𝔸).val e γ, q, eq ▸ j, ?_⟩
  have k := ih (γ,(Std.model 𝔸).val e γ) w ⟨p, q, ⟨⟨rfl, hp.1⟩, hp.2⟩, hq, j⟩
  apply follows_mono (join_emp w) k
  intro y hy
  rwa [LTyR.at_wk] at hy

section

variable {L L' : LTyR (Std.thr 𝔸).parts Γ l} {M M' : LTyR (Std.thr 𝔸).parts Γ k}
variable {r : CTm (Std.thr 𝔸) Γ l .reg} {t : CTm (Std.thr 𝔸) Γ l (.lab k)}
variable {Q F : CAssn (Std.thr 𝔸) Γ} {A : Std.sig.Ty} {H : CAssn (Std.thr 𝔸) (A :: Γ)}

private theorem trace_app {t : CTm (Std.thr 𝔸) Γ l (.lab (.arr A))} {φ : Fx}
    (ih : LabReach L t (.arr A H φ)) (v : Tm Std.sig .pure Γ A) :
    Reaches L (.app t v) (H.subst v) := by
  intro γ w hw
  change Follows t γ ((Std.model 𝔸).val v γ) w _
  rw [← (Std.thr 𝔸).val_eq]
  exact ih γ _ w hw

private theorem trace_lam {u : CTm (Std.thr 𝔸) (A :: Γ) l .reg} {φ : Fx}
    (ih : Reaches L.wk u H) : LabReach L (.lam u) (.arr A H φ) := by
  intro γ x w hw
  apply follows_mono (join_emp w) (ih (γ,x) w hw)
  intro y hy
  rwa [LTyR.at_wk] at hy

private theorem trace_frameLab (ih : LabReach L t M) : LabReach (L.star F) t (M.star F) := by
  intro γ x w hw
  rw [LTyR.at_star] at hw
  obtain ⟨a, b, ha, hb, j⟩ := hw
  apply follows_mono j (ih γ x a ha)
  intro y hy
  rw [LTyR.at_star]
  exact ⟨a, b, hy, hb, j⟩

private theorem trace_frameReg (ih : Reaches L r Q) : Reaches (L.star F) r (Q.star F) := by
  rintro γ w ⟨p, q, hp, hq, j⟩
  apply follows_mono j (ih γ p hp)
  intro y hy
  rw [LTyR.at_star]
  exact ⟨p, q, hy, hq, j⟩

private theorem trace_exReg (ih : Reaches L.wk r.wk H) : Reaches L r H.ex := by
  rintro γ w ⟨b, hb⟩
  have h := (follows_wk r γ b () w _).mp (ih (γ,b) w hb)
  apply follows_mono (join_emp w) h
  intro y hy
  rwa [LTyR.at_wk] at hy

private theorem change_reg (he : L.set Fx.none = L'.set Fx.none)
    (ih : Reaches L r Q) : Reaches L' r Q := by
  intro γ w hw
  apply follows_mono (join_emp w) (ih γ w hw)
  intro y hy
  rwa [← LTyR.at_eq_of_set_eq he]

private theorem change_lab (he : L.set Fx.none = L'.set Fx.none)
    (he' : M.set Fx.none = M'.set Fx.none) (ih : LabReach L t M) : LabReach L' t M' := by
  intro γ a w hw
  rw [← LTyR.at_eq_of_set_eq he'] at hw
  apply follows_mono (join_emp w) (ih γ a w hw)
  intro y hy
  rwa [← LTyR.at_eq_of_set_eq he]

private theorem narrow_reg (h : SubD L' L) (ih : Reaches L r Q) : Reaches L' r Q :=
  fun γ w hw => follows_mono (join_emp w) (ih γ w hw) (fun y hy => h.sound.1 γ y hy)

private theorem narrow_lab (h : SubD L' L) (ih : LabReach L t M) : LabReach L' t M :=
  fun γ x w hw => follows_mono (join_emp w) (ih γ x w hw) (fun y hy => h.sound.1 γ y hy)

end

set_option maxHeartbeats 1200000 in
private theorem trace {j : CJudg (Std.thr 𝔸) 𝓔} (d : CDer (Std.specs 𝔸) 𝓔 Ax j) : Trace j := by
  induction d
  all_goals try assumption
  case stoup => exact fun _ _ _ h => h
  case app t _ _ v _ ih => exact trace_app ih v
  case lam ih => exact trace_lam ih
  case narrowReg h ih => exact narrow_reg h ih
  case narrowLab h ih => exact narrow_lab h ih
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (g γ a w)
  case frameLab ih => exact trace_frameLab ih
  case exLab t _ ih =>
    intro γ a w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    have h := (follows_wk t γ b a w _).mp (ih (γ,b) a w hb)
    apply follows_mono (join_emp w) h
    intro y hy
    rwa [LTyR.at_wk] at hy
  case thenLab ih =>
    intro γ a w hw
    rw [LTyR.at_seq] at hw
    apply follows_mono (join_emp w) (ih γ a w hw)
    intro y hy
    rwa [LTyR.at_seq]
  case eqEffectLab _ he _ _ ih _ _ =>
    intro γ a w hw
    rw [← LTyR.at_eq_of_set_eq he] at hw
    exact ih γ a w hw
  case bot => exact fun _ _ h => h.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case frameReg ih => exact trace_frameReg ih
  case roInv ih =>
    rintro γ w ⟨p, q, ⟨hp, inv⟩, hq, j⟩
    apply follows_mono j (ih γ p hp)
    intro y hy
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, q, ⟨hy, inv⟩, hq, j⟩
  case thenReg ih =>
    intro γ w hw
    apply follows_mono (join_emp w) (ih γ w hw)
    intro y hy
    rwa [LTyR.at_seq]
  case exReg r _ _ ih => exact trace_exReg ih
  case opFresh f v e F r ε hf _ ih =>
    cases f <;> try exact fun _ _ _ => trivial
    cases hf
  case op ih => exact trace_op ih
  case congOp ih => exact ⟨trace_op ih.1, trace_op ih.2⟩
  case congOpFresh f v e F r s hf _ ih =>
    cases f <;> try exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    cases hf
  case congApp ih => exact ⟨trace_app ih.1 _, trace_app ih.2 _⟩
  case congLam ih => exact ⟨trace_lam ih.1, trace_lam ih.2⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case eqConseq he h => exact ⟨fun γ w hw => h.1 γ w (he γ hw), fun γ w hw => h.2 γ w (he γ hw)⟩
  case eqOr h g => exact ⟨fun γ w hw => hw.elim (h.1 γ w) (g.1 γ w), fun γ w hw => hw.elim (h.2 γ w) (g.2 γ w)⟩
  case eqEx h => exact ⟨trace_exReg h.1, trace_exReg h.2⟩
  case eqBot => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  case eqFrameReg h => exact ⟨trace_frameReg h.1, trace_frameReg h.2⟩
  case eqFrameLab h => exact ⟨trace_frameLab h.1, trace_frameLab h.2⟩
  case eqNarrowReg he h => exact ⟨narrow_reg he h.1, narrow_reg he h.2⟩
  case eqNarrowLab he h => exact ⟨narrow_lab he h.1, narrow_lab he h.2⟩
  case eqSubLab he h =>
    exact ⟨fun γ a w hw => h.1 γ a w (he.sound.1 γ a hw), fun γ a w hw => h.2 γ a w (he.sound.1 γ a hw)⟩
  case effReg he h => exact ⟨change_reg he h.1, change_reg he h.2⟩
  case effLab he he' h => exact ⟨change_lab he he' h.1, change_lab he he' h.2⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ _ => trivial⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

variable {μ : Mode} {L : LTyR (Std.thr 𝔸).parts Γ l} {A : Std.sig.Ty} {b : Bool}
variable {r s : CTm (Std.thr 𝔸) Γ l .reg} {Q : CAssn (Std.thr 𝔸) Γ}
variable {u v : CTm (Std.thr 𝔸) (A :: Γ) l .reg} {H : CAssn (Std.thr 𝔸) (A :: Γ)} {φ : Fx}

private theorem unlam (hr : LabReach L (.lam u) (.arr A H φ)) : Reaches L.wk u H := by
  rintro ⟨γ,x⟩ w hw
  have h : Follows u (γ,x) () w (fun y => w ∈ L.at γ y) := hr γ x w hw
  apply follows_mono (join_emp w) h
  intro y hy
  rwa [LTyR.at_wk]

theorem reaches {ε : 𝓔.E Γ} (d : CDer (Std.specs 𝔸) 𝓔 Ax (.reg μ L r Q ε)) :
    Reaches L r Q :=
  trace d

theorem reaches_lam (d : CDer (Std.specs 𝔸) 𝓔 Ax (.lab μ L (.lam u) (.arr A H φ))) :
    Reaches L.wk u H :=
  unlam (trace d)

theorem reaches_eq_reg (d : CDer (Std.specs 𝔸) 𝓔 Ax (.eqReg b L r s Q)) :
    Reaches L r Q ∧ Reaches L s Q :=
  trace d

theorem reaches_eq_lam (d : CDer (Std.specs 𝔸) 𝓔 Ax (.eqLab b L (.lam u) (.lam v) (.arr A H φ))) :
    Reaches L.wk u H ∧ Reaches L.wk v H :=
  ⟨unlam (trace d).1, unlam (trace d).2⟩

end Silmaril.SSA.StoupRead.Proofs
