module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.HeapTypicality.Blocks.Thms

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

/-- An action of value substitutions on effects compatible with the base rules.
`le_subst` reindexes the precondition as well as both effects. -/
structure EffectSubst (𝓔 : EffAlg I) where
  map : {Γ Δ : Ctx S} → Subst Γ Δ → 𝓔.E Γ → 𝓔.E Δ
  map_id {Γ : Ctx S} (a : 𝓔.E Γ) : map (Subst.id Γ) a = a
  map_comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (a : 𝓔.E Γ) :
    map τ (map σ a) = map (σ.comp τ) a
  of_wk {Γ : Ctx S} {A : S.Ty} (a : 𝓔.E Γ) :
    map (Subst.ofRen (Ren.wk (A := A))) a = 𝓔.wk a
  wk {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (a : 𝓔.E Γ) :
    map (σ.lift (A := A)) (𝓔.wk a) = 𝓔.wk (map σ a)
  fx {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a : 𝓔.E Γ) : 𝓔.fx (map σ a) = 𝓔.fx a
  le_subst {Γ Δ : Ctx S} (σ : Subst Γ Δ) {P : Assn I Γ} {a b : 𝓔.E Γ} :
    𝓔.le P a b → 𝓔.le (P.substS σ) (map σ a) (map σ b)
  act {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) :
    map σ (𝓔.act f v) = 𝓔.act f (v.subst σ)
  seq {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a b : 𝓔.E Γ) :
    map σ (𝓔.seq a b) = 𝓔.seq (map σ a) (map σ b)
  join {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a b : 𝓔.E Γ) :
    map σ (𝓔.join a b) = 𝓔.join (map σ a) (map σ b)
  one {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.one = 𝓔.one
  inhale {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.inhale = 𝓔.inhale
  exhale {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.exhale = 𝓔.exhale
  observe {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.observe = 𝓔.observe
  new {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.new = 𝓔.new
  par {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.par = 𝓔.par

/-- The exit of the total premise of `replace` promises a name fresh for the
entire environment. Require equal supports when that equation is available. -/
def Admissible (I : Model 𝔸 S W) (R : Rule → Prop) {Γ Δ : Ctx S} (σ : Subst Γ Δ) : Prop :=
  R .replace → ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ

/-- Value context of any of the four base judgments. -/
def ctx : Judg I 𝓔 → Ctx S
  | .reg (Γ := Γ) .. | .lab (Γ := Γ) .. | .eqReg (Γ := Γ) .. | .eqLab (Γ := Γ) .. => Γ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect. -/
noncomputable def subst (g : EffectSubst 𝓔) : (j : Judg I 𝓔) → {Δ : Ctx S} → Subst (ctx j) Δ →
    Judg I 𝓔
  | .reg μ L r P ε, _, σ => .reg μ (L.substS σ) (r.subst σ) (P.substS σ) (g.map σ ε)
  | .lab μ L t M, _, σ => .lab μ (L.substS σ) (t.subst σ) (M.substS σ)
  | .eqReg L r r' P, _, σ => .eqReg (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)
  | .eqLab L t t' M, _, σ => .eqLab (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ)

/-- What (S3) says of a judgement: every admissible instance of it by a substitution is derivable, with the
rules `R`. -/
def SubstOK (g : EffectSubst 𝓔) (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (g.map σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg (Γ := Γ) L r r' P => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.eqReg (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ))
  | .eqLab (Γ := Γ) L t t' M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.eqLab (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ))

/-- The heap table is indexed by contexts but its predicates are constant under substitution. -/
noncomputable def heapSubst (N : Type) [DecidableEq N] [Infinite N] :
    EffectSubst (HeapTypicality.effects N) where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl
end SSA.BaseStructure
