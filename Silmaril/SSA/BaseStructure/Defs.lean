module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms

/-!
# Structural rules for the base judgment

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/- Krishnaswami's rule generator, applied to the base derivation itself. -/
derive_rule_set Ref.Der as Rule, On
deriving instance DecidableEq for Rule

derive_rule_step Ref.Der as Rule, Step

/-- The fragment of (F2) and (F5) needed to move a suffix to the leaves. -/
structure ThenLaws (𝓔 : EffAlg I) : Prop where
  wk_seq {Γ : Ctx S} {A : S.Ty} (a b : 𝓔.E Γ) :
    𝓔.seq (𝓔.wk (A := A) a) (𝓔.wk b) = 𝓔.wk (𝓔.seq a b)
  fx_wk_eq {Γ : Ctx S} {A : S.Ty} (a : 𝓔.E Γ) : 𝓔.fx (𝓔.wk (A := A) a) = 𝓔.fx a
  fx_seq_eq {Γ : Ctx S} (a b : 𝓔.E Γ) : 𝓔.fx (𝓔.seq a b) = (𝓔.fx a).both (𝓔.fx b)
  seq_assoc {Γ : Ctx S} (P : Assn I Γ) (a b d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq a (𝓔.seq b d)) (𝓔.seq (𝓔.seq a b) d)
  join_seq_le {Γ : Ctx S} (P : Assn I Γ) (a b d : 𝓔.E Γ) :
    𝓔.le P (𝓔.join (𝓔.seq a d) (𝓔.seq b d)) (𝓔.seq (𝓔.join a b) d)
  one_le_seq {Γ : Ctx S} (P : Assn I Γ) (d : 𝓔.E Γ) : 𝓔.le P 𝓔.one (𝓔.seq 𝓔.one d)
  seq_mono_left {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (h : 𝓔.le P a b) (d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq a d) (𝓔.seq b d)
  seq_mono_right {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (h : 𝓔.le P a b) (d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq d a) (𝓔.seq d b)

/-- The base label rule takes arbitrary meanings. Represent them when that rule is enabled. -/
def Represents (𝓔 : EffAlg I) : Prop :=
  ∀ (Γ : Ctx S) (φ : Fx), ∃ d : 𝓔.E Γ, 𝓔.fx d = φ

/-- The rules of `R` other than the two rules `then`, with `sub-effect`; and, where `R` has a rule
`eq-effect`, with the two rules `eff` of equations. -/
def Rule.NoThen (R : Rule → Prop) (c : Rule) : Prop :=
  (R c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ c = .subEffectReg ∨
    ((R .eqEffectReg ∨ R .eqEffectLab) ∧ (c = .effEq ∨ c = .effEqLab))

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def ThenOK (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => On Sg 𝓔 R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, On Sg 𝓔 R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => On Sg 𝓔 R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, On Sg 𝓔 R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg L r r' P => On Sg 𝓔 R (.eqReg L r r' P)
  | .eqLab L t t' M => On Sg 𝓔 R (.eqLab L t t' M)

/-- (F6) for extending a precondition by a separating frame. -/
def FrameLaw (𝓔 : EffAlg I) : Prop :=
  ∀ {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (F : Assn I Γ),
    𝓔.le P a b → 𝓔.le (P.star F) a b

/-- The rules of `R` other than the rules `frame`, of typing and of equality. -/
def Rule.NoFrame (R : Rule → Prop) (c : Rule) : Prop :=
  R c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .frameEq ∧ c ≠ .frameEqLab

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def FrameOK (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : Assn I Γ, On Sg 𝓔 R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : Assn I Γ, On Sg 𝓔 R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) L r r' P => ∀ F : Assn I Γ,
      On Sg 𝓔 R (.eqReg (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) L t t' M => ∀ F : Assn I Γ,
      On Sg 𝓔 R (.eqLab (L.star F) t t' (M.star F))

end SSA.BaseStructure
