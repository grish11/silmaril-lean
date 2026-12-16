module

public import Silmaril.SSA.RuleCorrespondence.Formers
import Silmaril.Proofs.SSA.RuleCorrespondence.Inversion

/-!
# Which rules must a typing admit?

New inversion results for the threaded calculus of Neel Krishnaswami's
*ssa-v2* (S6, S10). See `NOTICES/KrishnaswamiSSA`. These necessary
conditions even allow invariant and equality-based effect rules.
-/

public section

namespace SSA.RuleCorrespondence

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {k l : S.LTy} {L : LTyR T.parts Γ k}
  {E : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {R : CRule → Prop} {X : CJudg T E → Prop}
  {μ : Mode} {r : CTm T Γ k .reg} {t : CTm T Γ k (.lab l)} {c : CRule}
  {P : CAssn T Γ} {M : LTyR T.parts Γ l} {ε : E.E Γ}

/-- Exhaustive for nonstructural region steps with arbitrary premise relation. -/
theorem region_step (hc : c.isStr = false) (h : CStep Sg E Ax X c (.reg μ L r P ε)) :
    c ∈ tags μ r :=
  Proofs.region_step hc h

/-- Includes the empty record as well as the two recursive entry rules. -/
theorem label_step (hc : c.isStr = false) (h : CStep Sg E Ax X c (.lab μ L t M)) :
    c ∈ tags μ t :=
  Proofs.label_step hc h

/-- Even with all effect rules enabled, a satisfiable region typing needs
an admitted tag at its root, possibly at the stronger total mode. -/
theorem region_needs_tag (h : CDerOn Sg E Ax R (.reg μ L r P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) : ∃ ν c, Mode.Below μ ν ∧ c ∈ tags ν r ∧ R c :=
  Proofs.region_needs_tag h hp

/-- There is no bottom rule for labels. No inhabitation premise is needed. -/
theorem label_needs_tag (h : CDerOn Sg E Ax R (.lab μ L t M)) :
    ∃ ν c, Mode.Below μ ν ∧ c ∈ tags ν t ∧ R c :=
  Proofs.label_needs_tag h

/-- Exact boundary for the empty label record, even when its stoup is empty. -/
theorem top_iff : CDerOn Sg E Ax R (.lab μ L .top .top) ↔ R .top :=
  Proofs.top_iff (L := L)

/-- A total fork on an inhabited input cannot be justified using the partial tag
and structural rules. Inhabitation here concerns the input assertion. -/
theorem fork_total_required {A B : FmlIn T Γ} {child : CTm T Γ (.arr .unit) .reg}
    {parent : CTm T (.base T.tid :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg .tot L (.fork A B child parent) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) : R .forkTotal :=
  Proofs.fork_total_required h hp

/-- Inhabitation at one environment forces precision at *all* environments,
even under disjunction, existential rules, invariants and effect transfer. -/
theorem fork_transfer {A B : FmlIn T Γ} {child : CTm T Γ (.arr .unit) .reg}
    {parent : CTm T (.base T.tid :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg μ L (.fork A B child parent) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) :
    (∀ δ, Precise T.sem (A.at δ)) ∧ (μ = .tot → ∀ δ, ∀ a ∈ T.sem (A.at δ), NoHeld a) :=
  Proofs.fork_transfer h hp

/-- Creation has the same global requirements as transfer to a child. -/
theorem newlock_transfer {A : FmlIn T Γ} {body : CTm T (.base T.lck :: Γ) k .reg}
    (h : CDerOn Sg E Ax R (.reg μ L (.newlock A body) P ε)) {γ : I.env Γ}
    (hp : (P.sat γ).Nonempty) :
    (∀ δ, Precise T.sem (A.at δ)) ∧ (μ = .tot → ∀ δ, ∀ a ∈ T.sem (A.at δ), NoHeld a) :=
  Proofs.newlock_transfer h hp

end SSA.RuleCorrespondence
