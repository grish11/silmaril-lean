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

private def Trace : CJudg (Std.thr 𝔸) 𝓔 → Prop
  | .reg _ L r Q _ => Reaches L r Q
  | .lab _ L t M => ∀ γ x z, z ∈ M.at γ x → Follows t γ x z (fun y => z ∈ L.at γ y)
  | _ => True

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

set_option maxHeartbeats 1200000 in
private theorem trace {j : CJudg (Std.thr 𝔸) 𝓔} (d : CDer (Std.specs 𝔸) 𝓔 Ax j) : Trace j := by
  induction d
  all_goals try assumption
  case stoup => exact fun _ _ _ h => h
  case app t _ _ v _ ih =>
    intro γ w hw
    change Follows t γ ((Std.model 𝔸).val v γ) w _
    rw [← (Std.thr 𝔸).val_eq]
    exact ih γ _ w hw
  case lam ih =>
    intro γ x w hw
    apply follows_mono (join_emp w) (ih (γ,x) w hw)
    intro y hy
    rwa [LTyR.at_wk] at hy
  case narrowReg h ih =>
    exact fun γ w hw => follows_mono (join_emp w) (ih γ w hw) (fun y hy => h.sound.1 γ y hy)
  case narrowLab h ih =>
    exact fun γ x w hw => follows_mono (join_emp w) (ih γ x w hw) (fun y hy => h.sound.1 γ y hy)
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case meet h g =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (g γ a w)
  case frameLab ih =>
    intro γ x w hw
    rw [LTyR.at_star] at hw
    obtain ⟨a, b, ha, hb, j⟩ := hw
    apply follows_mono j (ih γ x a ha)
    intro y hy
    rw [LTyR.at_star]
    exact ⟨a, b, hy, hb, j⟩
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
  case frameReg ih =>
    rintro γ w ⟨p, q, hp, hq, j⟩
    apply follows_mono j (ih γ p hp)
    intro y hy
    rw [LTyR.at_star]
    exact ⟨p, q, hy, hq, j⟩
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
  case exReg r _ _ ih =>
    rintro γ w ⟨b, hb⟩
    have h := (follows_wk r γ b () w _).mp (ih (γ,b) w hb)
    apply follows_mono (join_emp w) h
    intro y hy
    rwa [LTyR.at_wk] at hy
  case opFresh f v e F r ε hf _ ih =>
    cases f <;> try exact fun _ _ _ => trivial
    cases hf
  case op ih => exact trace_op ih
  all_goals first | trivial | exact fun _ _ _ => trivial | exact fun _ _ _ _ => trivial

theorem reaches {μ : Mode} {L : LTyR (Std.thr 𝔸).parts Γ l}
    {r : CTm (Std.thr 𝔸) Γ l .reg} {Q : CAssn (Std.thr 𝔸) Γ} {ε : 𝓔.E Γ}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.reg μ L r Q ε)) : Reaches L r Q :=
  trace d

theorem reaches_lam {μ : Mode} {L : LTyR (Std.thr 𝔸).parts Γ l} {A : Std.sig.Ty}
    {r : CTm (Std.thr 𝔸) (A :: Γ) l .reg} {Q : CAssn (Std.thr 𝔸) (A :: Γ)} {ε : Fx}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.lab μ L (.lam r) (.arr A Q ε))) :
    Reaches L.wk r Q := by
  rintro ⟨γ,x⟩ w hw
  have h : Follows r (γ,x) () w (fun y => w ∈ L.at γ y) := trace d γ x w hw
  apply follows_mono (join_emp w) h
  intro y hy
  rwa [LTyR.at_wk]

end Silmaril.SSA.StoupRead.Proofs
