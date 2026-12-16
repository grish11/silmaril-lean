module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then
import Silmaril.Proofs.SSA.BaseStructure.Model
import Silmaril.Proofs.SSA.BaseStructure.Frame
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.NameSubst
import Silmaril.Proofs.SSA.BaseStructure.Value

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

end SSA.BaseStructure
