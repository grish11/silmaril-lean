module

public import Silmaril.SSA.RuleCorrespondence.Formers

/-!
# Which rules must a typing admit?

New inversion results for the threaded calculus of Neel Krishnaswami's
*ssa-v2* (S6, S10). See `NOTICES/KrishnaswamiSSA`. These necessary
conditions even allow invariant and equality-based effect rules.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {k l : S.LTy} {L : LTyR T.parts Γ k}
  {E : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {R : CRule → Prop} {X : CJudg T E → Prop}
  {μ : Mode} {r : CTm T Γ k .reg} {t : CTm T Γ k (.lab l)} {c : CRule}
  {P : CAssn T Γ} {M : LTyR T.parts Γ l} {ε : E.E Γ}

/-- Exhaustive for nonstructural region steps with arbitrary premise relation. -/
theorem region_step (hc : c.isStr = false) (h : CStep Sg E Ax X c (.reg μ L r P ε)) :
    c ∈ tags μ r := by
  cases h <;> first | contradiction | simp [tags]

/-- Includes the empty record as well as the two recursive entry rules. -/
theorem label_step (hc : c.isStr = false) (h : CStep Sg E Ax X c (.lab μ L t M)) :
    c ∈ tags μ t := by
  cases h <;> first | contradiction | simp [tags]

private theorem tags_wk {A : S.Ty} {P : S.CTy} (e : CTm T Γ k P) (μ : Mode) :
    tags μ (e.wk (A := A)) = tags μ e := by
  cases e <;> first | rfl | cases P <;> rfl

private def need (R : CRule → Prop) (μ : Mode) {P : S.CTy} (e : CTm T Γ k P) : Prop :=
  ∃ ν c, Mode.Below μ ν ∧ c ∈ tags ν e ∧ R c

private def eligible (μ : Mode) (A : FmlIn T Γ) : Prop :=
  (∀ γ, Precise T.sem (A.at γ)) ∧ (μ = .tot → ∀ γ, ∀ a ∈ T.sem (A.at γ), NoHeld a)

private def transfer (μ : Mode) : CTm T Γ k .reg → Prop
  | .fork A _ _ _ => eligible μ A
  | .newlock A _ => eligible μ A
  | _ => True

private theorem transfer_step (hc : c.isStr = false) (h : CStep Sg E Ax X c (.reg μ L r P ε)) :
    transfer μ r := by
  cases h <;> try contradiction
  all_goals try exact True.intro
  case fork p _ _ _ => exact ⟨p, fun h => nomatch h⟩
  case forkTotal p n _ _ _ => exact ⟨p, fun _ => n⟩
  case newlock p n _ _ => exact ⟨p, n⟩

private theorem transfer_part (h : transfer .tot r) : transfer .part r := by
  cases r <;> first | exact True.intro | exact ⟨h.1, fun e => nomatch e⟩

private theorem transfer_wk {B : S.Ty} (x : I.ty B) (h : transfer μ (r.wk (A := B))) :
    transfer μ r := by
  have aux : ∀ A : FmlIn T Γ, eligible μ (A.ren (Ren.wk (A := B))) → eligible μ A := by
    intro A ha
    constructor
    · intro γ
      simpa only [FmlIn.ren_at, Model.renEnv_wk] using ha.1 (γ, x)
    · intro m γ
      simpa only [FmlIn.ren_at, Model.renEnv_wk] using ha.2 m (γ, x)
  cases r <;> first | exact True.intro | exact aux _ h

private def claim (R : CRule → Prop) : CJudg T E → Prop
  | .reg μ _ r P _ => ∀ γ, (P.sat γ).Nonempty → need R μ r ∧ transfer μ r
  | .lab μ _ t _ => need R μ t
  | .eqReg .. | .eqLab .. => True

private theorem reg_claim (hc : R c) (h : CStep Sg E Ax (claim R) c (.reg μ L r P ε)) :
    claim R (.reg μ L r P ε) := by
  intro γ ⟨w, hw⟩
  cases hstr : c.isStr with
  | false => exact ⟨⟨μ, c, id, region_step hstr h, hc⟩, transfer_step hstr h⟩
  | true =>
    cases h with
    | conseq _ h hp => exact h γ ⟨w, hp γ hw⟩
    | frameReg _ h _ => exact h γ (by obtain ⟨a, _, ha, _⟩ := hw; exact ⟨a, ha⟩)
    | roInv _ h _ _ _ _ => exact h γ (by obtain ⟨a, _, ha, _⟩ := hw; exact ⟨a, ha.1⟩)
    | forgetReg h =>
      obtain ⟨⟨ν, c, _, ht, hc⟩, he⟩ := h γ ⟨w, hw⟩
      exact ⟨⟨ν, c, (fun e => nomatch e), ht, hc⟩, transfer_part he⟩
    | exReg _ h =>
      obtain ⟨x, hx⟩ := hw
      obtain ⟨hs, he⟩ := h (γ, x) ⟨w, hx⟩
      exact ⟨by simpa only [need, tags_wk] using hs, transfer_wk x he⟩
    | or _ a b => exact hw.elim (fun ha => a γ ⟨w, ha⟩) (fun hb => b γ ⟨w, hb⟩)
    | narrowReg _ h _ => exact h γ ⟨w, hw⟩
    | subEffectReg _ h _ => exact h γ ⟨w, hw⟩
    | thenReg _ h _ => exact h γ ⟨w, hw⟩
    | eqEffectReg _ h _ _ => exact h γ ⟨w, hw⟩
    | _ => contradiction

private theorem lab_claim (hc : R c) (h : CStep Sg E Ax (claim R) c (.lab μ L t M)) :
    need R μ t := by
  cases hstr : c.isStr with
  | false => exact ⟨μ, c, id, label_step hstr h, hc⟩
  | true =>
    cases h <;> try contradiction
    case forgetLab h =>
      obtain ⟨ν, c, _, ht, hc⟩ := h
      exact ⟨ν, c, (fun e => nomatch e), ht, hc⟩
    case exLab h => simpa only [claim, need, tags_wk] using h
    all_goals assumption

private theorem necessary {j : CJudg T E} (h : CDerOn Sg E Ax R j) : claim R j := by
  refine CDerOn.induction_step (motive := claim R) ?_ h
  intro c j hc hs
  have h' := CStep.mono (Y := claim R) (fun _ h => h.2) hs
  cases j with
  | reg => exact reg_claim hc h'
  | lab => exact lab_claim hc h'
  | eqReg | eqLab => trivial

/-- Even with all effect rules enabled, a satisfiable region typing needs
an admitted tag at its root, possibly at the stronger total mode. -/
theorem region_needs_tag (h : CDerOn Sg E Ax R (.reg μ L r P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) : ∃ ν c, Mode.Below μ ν ∧ c ∈ tags ν r ∧ R c := by
  exact (necessary h γ hp).1

/-- There is no bottom rule for labels. No inhabitation premise is needed. -/
theorem label_needs_tag (h : CDerOn Sg E Ax R (.lab μ L t M)) :
    ∃ ν c, Mode.Below μ ν ∧ c ∈ tags ν t ∧ R c := by
  exact necessary h

/-- Exact boundary for the empty label record, even when its stoup is empty. -/
theorem top_iff : CDerOn Sg E Ax R (.lab μ L .top .top) ↔ R .top := by
  constructor
  · intro h
    obtain ⟨ν, c, _, hc, ht⟩ := label_needs_tag h
    have e : c = .top := List.mem_singleton.mp hc
    exact e ▸ ht
  · intro h
    exact .top h μ

/-- A total fork on an inhabited input cannot be justified using the partial tag
and structural rules. Inhabitation here concerns the input assertion. -/
theorem fork_total_required {A B : FmlIn T Γ} {child : CTm T Γ (.arr .unit) .reg}
    {parent : CTm T (.base T.tid :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg .tot L (.fork A B child parent) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) : R .forkTotal := by
  obtain ⟨ν, c, hv, hc, ht⟩ := region_needs_tag h hp
  rw [hv rfl] at hc
  have e : c = .forkTotal := List.mem_singleton.mp hc
  exact e ▸ ht

/-- Inhabitation at one environment forces precision at *all* environments,
even under disjunction, existential rules, invariants and effect transfer. -/
theorem fork_transfer {A B : FmlIn T Γ} {child : CTm T Γ (.arr .unit) .reg}
    {parent : CTm T (.base T.tid :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg μ L (.fork A B child parent) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) :
    (∀ δ, Precise T.sem (A.at δ)) ∧ (μ = .tot → ∀ δ, ∀ a ∈ T.sem (A.at δ), NoHeld a) := by
  exact (necessary h γ hp).2

/-- Creation has the same global requirements as transfer to a child. -/
theorem newlock_transfer {A : FmlIn T Γ} {body : CTm T (.base T.lck :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg μ L (.newlock A body) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) :
    (∀ δ, Precise T.sem (A.at δ)) ∧ (μ = .tot → ∀ δ, ∀ a ∈ T.sem (A.at δ), NoHeld a) := by
  exact (necessary h γ hp).2

end SSA.RuleCorrespondence.Proofs
