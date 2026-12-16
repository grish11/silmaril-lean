module

public import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms
public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! Intersect two exit promises pointwise. The pinned label meet takes
the union of admissible heaps. See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

abbrev RuleOK (b : Rule) := (b ≠ .roInv ∧ b ≠ .eqEffectReg ∧ b ≠ .eqEffectLab) ∧ b ≠ .replace
abbrev Core {N : Type} [DecidableEq N] [Infinite N] := On (specs N) (HeapTypicality.effects N) RuleOK

def real : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → RTm (model N) Γ l p → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .lam t | _, _, _, .app t _
  | _, _, _, .let_ _ t | _, _, _, .letpair _ t | _, _, _, .op _ _ t => real t
  | _, _, _, .pair t u | _, _, _, .fix t u | _, _, _, .slet t u
  | _, _, _, .case _ t u => real t ∧ real u
  | _, _, _, _ => False

theorem real_embed {p} (u : LTm sig Γ l p) : real (embed (model N) u) := by
  induction u <;> simp_all [embed, real]

theorem embedded {p} (u : RTm (model N) Γ l p) (h : real u) :
    ∃ t, embed (model N) t = u := by
  induction u <;> try contradiction
  case stoup => exact ⟨.stoup, rfl⟩
  case top => exact ⟨.top, rfl⟩
  case abort v => exact ⟨.abort v, rfl⟩
  case fst _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.fst s, rfl⟩
  case snd _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.snd s, rfl⟩
  case lam _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.lam s, rfl⟩
  case op f v _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.op f v s, rfl⟩
  case app _ v ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.app s v, rfl⟩
  case let_ v _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.let_ v s, rfl⟩
  case letpair v _ ih => obtain ⟨s, rfl⟩ := ih h; exact ⟨.letpair v s, rfl⟩
  all_goals
    rename_i is it
    obtain ⟨s, rfl⟩ := is h.1
    obtain ⟨t, rfl⟩ := it h.2
  case pair => exact ⟨.pair s t, rfl⟩
  case fix => exact ⟨.fix s t, rfl⟩
  case slet => exact ⟨.slet s t, rfl⟩
  case case v => exact ⟨.case v s t, rfl⟩

theorem real_wk {p} {u : RTm (model N) Γ l p} (h : real u) : real (u.wk (A := A)) := by
  obtain ⟨t, rfl⟩ := embedded u h
  rw [RTm.wk, ← embed_ren]
  exact real_embed _

noncomputable def mix : {l : sig.LTy} → LTyR (model N) Γ l → LTyR (model N) Γ l → LTyR (model N) Γ l
  | _, .top, .top => .top
  | _, .arr A P _, .arr _ Q _ => .arr A (P.and Q) .none
  | _, .prod L M, .prod X Y => .prod (mix L X) (mix M Y)

variable (L X : LTyR (model N) Γ l)

theorem mix_at (γ : (model N).env Γ) (e : (model N).lab l) :
    (mix L X).at γ e = L.at γ e ∩ X.at γ e := by
  induction L <;> cases X
  case top => cases e
  case arr => rfl
  case prod ih ik _ _ => cases e <;> first | exact ih _ _ | exact ik _ _

theorem mix_wk : mix (L.wk (A := A)) X.wk = (mix L X).wk := by
  induction L <;> cases X <;> simp_all [mix, LTyR.wk, LTyR.map, Assn.and, Assn.map]

theorem mix_set : (mix L X).set .none = mix L X := by
  induction L <;> cases X <;> simp_all [mix, LTyR.set]

theorem sub (h : ∀ γ, X.at γ ≤ L.at γ) : SubD L (X.set .none) := by
  induction L with
  | top => cases X; exact .top
  | arr => cases X; exact .arr (fun y => h y.1 y.2) (Fx.le_none _)
  | prod _ _ ih ik =>
    cases X
    exact .prod (ih _ (fun γ e => h γ (.inl e))) (ik _ (fun γ e => h γ (.inr e)))

theorem sub_mix {L' : LTyR (model N) Γ l} (h : ∀ γ, (mix L X).at γ ≤ L'.at γ) :
    SubD L' (mix L X) := by
  rw [← mix_set L X]
  exact sub _ _ h

theorem mix_mono {K : LTyR (model N) Γ l} (h : ∀ γ, L.at γ ≤ K.at γ) :
    SubD (mix K X) (mix L X) :=
  sub_mix _ _ fun γ e => by rw [mix_at, mix_at]; exact Set.inter_subset_inter_left _ (h γ e)

theorem wk_at (γ : (model N).env Γ) (a : (model N).ty A) : L.wk.at (γ, a) = L.at γ :=
  funext (L.at_wk _)

theorem prod_at (M : LTyR (model N) Γ k) (γ) :
    (L.prod M).at γ = Sum.elim (L.at γ) (M.at γ) := by funext e; cases e <;> rfl

theorem label (B : sig.Ty) (t : RTm (model N) Γ l (.lab k)) :
    ∃ M : LTyR (model N) Γ k, ∀ γ, M.at γ = wp (specs N) B t γ (L.at γ) :=
  label_of_family _ fun π γ => wp_smul π t γ (LTyR.at_smul_mem π L γ)

noncomputable def entry (B : sig.Ty) (r : RTm (model N) Γ l .reg) : Assn (model N) Γ :=
  ⟨fun γ => wp (specs N) B r γ (L.at γ) (),
   fun π γ => wp_smul (T := specs N) (B := B) π r γ (LTyR.at_smul_mem π L γ) ()⟩

end SSA.BasePreservation.Tightening.Proofs
