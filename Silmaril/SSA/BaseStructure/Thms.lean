module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then
import Silmaril.Proofs.SSA.BaseStructure.Model
import Silmaril.Proofs.SSA.BaseStructure.Frame
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.NameSubst
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.Scope
import Silmaril.Proofs.SSA.BaseStructure.Cut
import Silmaril.Proofs.SSA.BaseStructure.Weak

/-!
# Base structural metatheory

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-! ## Restricting the rules of the base judgment -/

/-- Enlarge the set of available rules. -/
theorem mono {R R' : Rule → Prop} {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) (hR : ∀ c, R c → R' c) : On Sg 𝓔 R' j :=
  Proofs.mono h hR

/-- Forget the rule restriction. -/
theorem toDer {R : Rule → Prop} {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Der Sg 𝓔 j :=
  Proofs.toDer h

/-- Lift any base derivation, including equations and axiom instances. -/
theorem toOn {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : On Sg 𝓔 (fun _ => True) j :=
  Proofs.toOn h

/-- A step with derivable premises makes a derivation. -/
theorem stepOn {R : Rule → Prop} {c : Rule} {j : Judg I 𝓔} (hc : R c)
    (h : Step Sg 𝓔 (On Sg 𝓔 R) c j) : On Sg 𝓔 R j :=
  Proofs.stepOn hc h

/-! ## S13 for base derivations -/

/-- The first half of what (S13) says of a judgement. -/
theorem original {R : Rule → Prop} {j : Judg I 𝓔} (h : ThenOK Sg R j) :
    On Sg 𝓔 R j :=
  Proofs.original h

/-- (S13), in the form of the induction. -/
theorem thenOK {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : ThenOK Sg (Rule.NoThen R) j :=
  Proofs.thenOK f rep h

/-- Eliminate both then rules throughout a base derivation. -/
theorem noThen {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoThen R) j :=
  Proofs.noThen f rep h

/-- S13 for the unrestricted base judgment. -/
theorem der_iff_noThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  Proofs.der_iff_noThen f rep

/-! ## The heap effect table -/

/-- The standard heap algebra represents all three-predicate meanings. -/
theorem heap_represents (N : Type) [DecidableEq N] [Infinite N] :
    Represents (HeapTypicality.effects N) :=
  Proofs.heap_represents N

/-- S13 applies to the standard heap effect table. -/
theorem heap_then (N : Type) [DecidableEq N] [Infinite N] :
    ThenLaws (HeapTypicality.effects N) :=
  Proofs.heap_then N

theorem heap_frame (N : Type) [DecidableEq N] [Infinite N] :
    FrameLaw (HeapTypicality.effects N) :=
  Proofs.heap_frame N

/-! ## S5 and simultaneous elimination -/

/-- (S5), in the form of the induction. -/
theorem frameOK {R : Rule → Prop} {j : Judg I 𝓔}
    (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : FrameOK Sg (Rule.NoFrame R) j :=
  Proofs.frameOK f h

/-- S5 preserves every other rule restriction exactly. -/
theorem noFrame {R : Rule → Prop} {j : Judg I 𝓔} (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoFrame R) j :=
  Proofs.noFrame f h

/-- All four base frame rules can be removed at once. -/
theorem der_iff_noFrame (f : FrameLaw 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun _ => True)) j :=
  Proofs.der_iff_noFrame f

/-- Neither elimination reintroduces the other's excluded rules. -/
theorem der_iff_noThen_noFrame (f : ThenLaws 𝓔) (rep : Represents 𝓔) (g : FrameLaw 𝓔)
    {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)) j :=
  Proofs.der_iff_noThen_noFrame f rep g

/-! ## Substitutions on base terms -/

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ :=
  Proofs.subst_ofRen t ρ

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  Proofs.subst_subst t σ τ

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  Proofs.wk_eq_subst t

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk :=
  Proofs.subst_wk t σ

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) :=
  Proofs.ssubst_subst u θ σ

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) : (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk :=
  Proofs.ssubst_wk u θ

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : RTm I (A :: Γ) l P)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) :=
  Proofs.subst_subst₁ r v σ

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (r.subst₂ v w).subst σ = (r.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) :=
  Proofs.subst_subst₂ r v w σ

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : RTm I (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) :=
  Proofs.subst_substTop r h σ

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair :=
  Proofs.subst_pair r σ

theorem subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap :=
  Proofs.subst_ren_swap r σ

theorem subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift :=
  Proofs.subst_ren_wk_lift r σ

theorem subst_havoc {Γ Δ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : RTm I Γ l .reg)
    (σ : Subst Γ Δ) : (RTm.havoc Q r).subst σ = RTm.havoc (Q.substS σ) (r.subst σ) :=
  Proofs.subst_havoc Q r σ

/-- Composition on label assertions, including their bound parameter. -/
theorem subst_type_comp {Δ Θ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (L.substS σ).substS τ = L.substS (σ.comp τ) :=
  Proofs.subst_type_comp L σ τ

theorem subst_set {Δ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ) (φ : Fx) :
    (L.set φ).substS σ = (L.substS σ).set φ :=
  Proofs.subst_set L σ φ

theorem subst_set_eq {Δ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {φ : Fx}
    (h : L.set φ = L'.set φ) (σ : Subst Γ Δ) : (L.substS σ).set φ = (L'.substS σ).set φ :=
  Proofs.subst_set_eq h σ

/-! ## Substitution and freshness -/

variable {R : Rule → Prop} {Δ : Ctx S} {A B C : S.Ty}

theorem admissible_lift {σ : Subst Γ Δ} (hg : Admissible I R σ) :
    Admissible I R (σ.lift (A := A)) :=
  Proofs.admissible_lift hg

theorem admissible_single (v : Tm S .pure Γ A) :
    Admissible I R ((Subst.id Γ).cons v) :=
  Proofs.admissible_single v

theorem subst_fresh₂ (σ : Subst Γ Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    (Assn.fresh₂ : Assn I (B :: A :: Γ)).substS σ.lift.lift = Assn.fresh₂ :=
  Proofs.subst_fresh₂ σ hs

theorem subst_swap (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren Ren.swap).substS σ.lift.lift = (P.substS σ.lift.lift).ren Ren.swap :=
  Proofs.subst_swap P σ

theorem subst_skip (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren (Ren.wk (A := C)).lift.lift).substS σ.lift.lift.lift =
      (P.substS σ.lift.lift).ren Ren.wk.lift.lift :=
  Proofs.subst_skip P σ

theorem subst_thr {l : S.LTy} {r : RTm I Γ l .reg} (ht : r.Thr) (σ : Subst Γ Δ) :
    (r.subst σ).Thr :=
  Proofs.subst_thr ht σ

theorem subst_valEq {v v' : Tm S .pure Γ A} (h : I.ValEq v v') (σ : Subst Γ Δ) :
    I.ValEq (v.subst σ) (v'.subst σ) :=
  Proofs.subst_valEq h σ

theorem subst_room {P : Assn I Γ} {Q : Assn I (A :: Γ)} (h : P.Room Q) (σ : Subst Γ Δ) :
    (P.substS σ).Room (Q.substS σ.lift) :=
  Proofs.subst_room h σ

theorem subst_noChoice {Q : Assn I (A :: B :: Γ)} (h : NoChoice Q) (σ : Subst Γ Δ) :
    NoChoice (Q.substS σ.lift.lift) :=
  Proofs.subst_noChoice h σ

theorem map_pred (g : EffectSubst 𝓔) (π : Pred) (σ : Subst Γ Δ) (ε : 𝓔.E Γ) :
    𝓔.pred π (g.map σ ε) ↔ 𝓔.pred π ε :=
  Proofs.map_pred g π σ ε

/-! ## S2 and S3 on base derivations -/

/-- (S3), in the form of the induction. -/
theorem substOK (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq)
    {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : SubstOK g Sg R j :=
  Proofs.substOK g hq hq' h

/-- Simultaneous substitution with both sides of sub-effect reindexed. -/
theorem on_subst (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) {j : Judg I 𝓔} (h : On Sg 𝓔 R j)
    {Δ : Ctx S} (σ : Subst (ctx j) Δ) (hg : Admissible I R σ) :
    On Sg 𝓔 R (subst g j σ) :=
  Proofs.on_subst g hq hq' h σ hg

/-- Unrestricted derivations admit every support-preserving substitution. -/
theorem der_subst (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j) {Δ : Ctx S}
    (σ : Subst (ctx j) Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    Der Sg 𝓔 (subst g j σ) :=
  Proofs.der_subst g h σ hs

/-- S3. Removing the last variable needs no freshness assumption and permits all 123 rules. -/
theorem der_single (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    {A : S.Ty} (e : ctx j = A :: Γ) (v : Tm S .pure Γ A) :
    Der Sg 𝓔 (subst g j (e.symm ▸ (Subst.id Γ).cons v)) :=
  Proofs.der_single g h e v

/-- S2 for a derivation omitting `replace`. No support condition on the added variable. -/
theorem on_wk (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) :
    On Sg 𝓔 R (subst g j (Subst.ofRen (Ren.wk (A := A)))) :=
  Proofs.on_wk g hq hq' hn h A

/-! ## Sequencing on the active stoup -/

/-- The local restriction never adds a base typing. -/
theorem scoped_der {suffix : Prop} {j : Judg I 𝓔} (h : Scoped Sg 𝓔 suffix j) : Der Sg 𝓔 j :=
  Proofs.scoped_der h

/-- Global exclusion of `roInv` implies the local restriction. -/
theorem on_scoped {R : Rule → Prop} (hn : ¬ R .roInv) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : AtStoup Sg True j :=
  Proofs.on_scoped hn h

/-- S13 with the same local stoup restriction as S4. -/
theorem scopedThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 True j) : ScopedThen Sg j :=
  Proofs.scopedThen f rep h

/-! ## Substitution at the active stoup -/

/-- forget-↓, to a mode below. -/
theorem toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
    {P : Assn I Γ} {ε : 𝓔.E Γ} (h : Der Sg 𝓔 (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    Der Sg 𝓔 (.reg μ' L r P ε) :=
  Proofs.toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} (h : Der Sg 𝓔 (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : Der Sg 𝓔 (.lab μ' L t M) :=
  Proofs.toMode_lab h hμ

/-- Weakening in the native syntax of the base rules. -/
theorem weaken (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) : On Sg 𝓔 R (wk A j) :=
  Proofs.weaken g hq hq' hn h A

theorem mode_insert {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : On Sg 𝓔 NoReplace (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    On Sg 𝓔 NoReplace (.lab μ' L t M) :=
  Proofs.mode_insert h hμ

theorem wk_insert (g : EffectSubst 𝓔) {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {F : Assn I Γ}
    (ht : On Sg 𝓔 NoReplace (.lab μ L t (M.star F))) (A : S.Ty) :
    On Sg 𝓔 NoReplace (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  Proofs.wk_insert g ht A

theorem wk_inhale_seq (g : EffectSubst 𝓔) {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.seq 𝓔.inhale ε) = 𝓔.seq 𝓔.inhale (𝓔.wk ε) :=
  Proofs.wk_inhale_seq g ε

/-- S4 for both modes, with an arbitrary separating frame at the cut. -/
theorem stoupOK (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 False j) : StoupOK Sg j :=
  Proofs.stoupOK g f h

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyR I Γ l₀} {M : LTyR I Γ l}
  {t : RTm I Γ l₀ (.lab l)}

/-- S4 at the active stoup. The region keeps its effect, including the exits. -/
theorem ssubst_reg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hr : Scoped Sg 𝓔 True (.reg μ M r P ε)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.reg μ' L (r.ssubst t) P ε) :=
  Proofs.ssubst_reg g f a rep hr hm ht

/-- S4 at a label, with the output type unchanged. -/
theorem ssubst_lab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {s : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (hs : Scoped Sg 𝓔 True (.lab μ M s K)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.lab μ' L (s.ssubst t) K) :=
  Proofs.ssubst_lab g f a rep hs hm ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem ssubst_eqReg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {r r' : RTm I Γ l .reg}
    {P : Assn I Γ} {ε ε' : 𝓔.E Γ} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hr : Scoped Sg 𝓔 True (.reg .part M r P ε))
    (hr' : Scoped Sg 𝓔 True (.reg .part M r' P ε')) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (er : Der Sg 𝓔 (.eqReg M r r' P)) :
    Der Sg 𝓔 (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  Proofs.ssubst_eqReg g f a rep ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem ssubst_eqLab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {s s' : RTm I Γ l (.lab k)}
    {K : LTyR I Γ k} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hs : Scoped Sg 𝓔 True (.lab .part M s K))
    (hs' : Scoped Sg 𝓔 True (.lab .part M s' K)) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (es : Der Sg 𝓔 (.eqLab M s s' K)) :
    Der Sg 𝓔 (.eqLab L (s.ssubst t) (s'.ssubst t') K) :=
  Proofs.ssubst_eqLab g f a rep ht ht' hs hs' et es

/-! ## Scope of weakening -/

/-- Omitting the two equality-based effect changes suffices in a typing. -/
theorem typing_noReplace {R : Rule → Prop} (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : IsTyping j → On Sg 𝓔 NoReplace j :=
  Proofs.typing_noReplace hr hl h

/-- Weakening by a sort carrying no names allows even `replace`. -/
theorem weaken_nameFree (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    (A : S.Ty) (hA : ∀ a : I.ty A, supp (𝔸 := 𝔸) a = ∅) : Der Sg 𝓔 (wk A j) :=
  Proofs.weaken_nameFree g h A hA

/-- An old exit's freshness need not imply freshness for an extended environment.
Use the same supported value as the new variable and the promised witness. -/
theorem fresh₂_not_preserved {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (y : I.ty B) (w : W)
    (hy : (supp (𝔸 := 𝔸) y).Nonempty) (hf : Disjoint (supp (𝔸 := 𝔸) y) (supp γ)) :
    ¬ ((Assn.fresh₂ : Assn I (B :: A :: Γ)).substS
      (Subst.ofRen (Ren.wk (A := B))).lift.lift).Entails Assn.fresh₂ :=
  Proofs.fresh₂_not_preserved γ a y w hy hf

end SSA.BaseStructure
