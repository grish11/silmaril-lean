module

public import Silmaril.SSA.BaseStructure.Weakening.Defs
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Terms
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Rules
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Code
import Silmaril.Proofs.SSA.BaseStructure.Weakening.Failure

/-!
# Weakening and the freshness condition in replace

New proof for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md` §1.3.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Weakening

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

variable {Δ : Ctx Std.sig} {A : Std.sig.Ty} {l : Std.sig.LTy} {P : Std.sig.CTy}

theorem specs_valid (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (f : Std.SEOp) :
    ((specs 𝔸).sp f).Valid ((specs 𝔸).fresh f) :=
  Proofs.specs_valid 𝔸 f

theorem val_ptr (x : Var Γ (.base .loc)) (γ : (Std.model 𝔸).env Γ) :
    (Std.model 𝔸).val (ptr x) γ = Val.name ((Std.model 𝔸).var x γ) :=
  Proofs.val_ptr x γ

theorem input_post (x : Var Γ (.base .loc)) (f : Std.SEOp)
    (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) (e : Tm Std.sig .pure Γ ((specs 𝔸).sp f).G) :
    (((specs 𝔸).sp f).postAt (input x f v) e).Entails (((specs 𝔸).sp f).postAt v e) :=
  Proofs.input_post x f v e

theorem input_pre (x : Var Γ (.base .loc)) (f : Std.SEOp)
    (v : Tm Std.sig .pure Γ (Std.sig.esrc f)) (e : Tm Std.sig .pure Γ ((specs 𝔸).sp f).G) :
    ((specs 𝔸).sp f).preAt (input x f v) e = ((specs 𝔸).sp f).preAt v e :=
  Proofs.input_pre x f v e

theorem input_eq (x : Var Γ (.base .loc)) (f : Std.SEOp)
    {v u : Tm Std.sig .pure Γ (Std.sig.esrc f)} (h : (Std.model 𝔸).ValEq v u) :
    (Std.model 𝔸).ValEq (input x f v) (input x f u) :=
  Proofs.input_eq x f h

theorem redirect_subst (r : RTm (Std.model 𝔸) Γ l P)
    (x : Var Γ (.base .loc)) (y : Var Δ (.base .loc)) (σ : Subst Γ Δ) (h : σ x = .var y) :
    (redirect x r).subst σ = redirect y (r.subst σ) :=
  Proofs.redirect_subst r x y σ h

theorem redirect_ren (r : RTm (Std.model 𝔸) Γ l P) (x : Var Γ (.base .loc)) (ρ : Ren Γ Δ) :
    redirect (ρ x) (r.ren ρ) = (redirect x r).ren ρ :=
  Proofs.redirect_ren r x ρ

theorem redirect_wk (r : RTm (Std.model 𝔸) Γ l P) (x : Var Γ (.base .loc)) :
    redirect (.s x) (r.wk (A := A)) = (redirect x r).wk :=
  Proofs.redirect_wk r x

theorem redirect_ssubst {k : Std.sig.LTy} (r : RTm (Std.model 𝔸) Γ l P)
    (t : RTm (Std.model 𝔸) Γ k (.lab l)) (x : Var Γ (.base .loc)) :
    redirect x (r.ssubst t) = (redirect x r).ssubst (redirect x t) :=
  Proofs.redirect_ssubst r t x

/-- Every base rule preserves derivability after changing the stored pointer. -/
theorem redirect_der {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (d : Der (specs 𝔸) (HeapTypicality.effects 𝔸) j) (x : Var (ctx j) (.base .loc)) :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (redirected j x) :=
  Proofs.redirect_der d x

theorem result_iff (a : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    w ∈ (result 𝔸).sat ((PUnit.unit, a), v) ↔ v = .name a ∧ w = emp :=
  Proofs.result_iff a v w

theorem empty_support (γ : (Std.model 𝔸).env []) : supp (𝔸 := 𝔸) γ = ∅ :=
  Proofs.empty_support γ

/-- The closed equation is derivable by one use of replacement. -/
theorem closed_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (equation 𝔸) :=
  Proofs.closed_equation 𝔸

/-- With the standard allocation contract the redirected code returns the context pointer. -/
theorem exact_left (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ ε : Fx, ValidReg (I := Std.model 𝔸) .tot (.arr (.base Std.SBase.val) (result 𝔸) Fx.one)
      (aimed 𝔸) .emp ε :=
  Proofs.exact_left 𝔸

theorem direct_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ ε : Fx, ValidReg (I := Std.model 𝔸) .tot (.arr (.base Std.SBase.val) .top Fx.one)
      (forward (direct 𝔸)) .emp ε :=
  Proofs.direct_total 𝔸

/-- Replacement identifies both closed implementations with the same specification. -/
theorem region_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (regionTyping 𝔸 .tot Fx.detNb) :=
  Proofs.region_total 𝔸

theorem label_total (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (labelTyping 𝔸 .tot Fx.detNb) :=
  Proofs.label_total 𝔸

theorem closed_label_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Der (specs 𝔸) (HeapTypicality.effects 𝔸) (labelEquation 𝔸) :=
  Proofs.closed_label_equation 𝔸

/-- No weakening of a closed region agrees with the redirected implementation. -/
theorem separates (r : RTm (Std.model 𝔸) [] (.arr (.base .val)) .reg) :
    ¬ AgreeReg (aimed 𝔸) (r.wk (A := .base Std.SBase.loc)) .emp :=
  Proofs.separates r

/-- Weakening this equation by a single location fails even with all 123 rules. -/
theorem open_equation_underivable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ Der (specs 𝔸) (HeapTypicality.effects 𝔸) (wk (.base Std.SBase.loc) (equation 𝔸)) :=
  Proofs.open_equation_underivable 𝔸

/-- The weakened equation is true in the standard machine. -/
theorem open_equation_valid (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    (wk (.base Std.SBase.loc) (equation 𝔸)).Valid :=
  Proofs.open_equation_valid 𝔸

/-- Every proof of this closed equation uses replacement. -/
theorem replace_needed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ On (specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (equation 𝔸) :=
  Proofs.replace_needed 𝔸

end SSA.BaseStructure.Weakening
