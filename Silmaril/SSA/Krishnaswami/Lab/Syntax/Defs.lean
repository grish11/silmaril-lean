module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

/-!
# λ_lab: intrinsically typed syntax (notes §3.2)

The judgements `Γ | k : L ⊢ t : M` (label terms) and `Γ | k : L ⊢ r : R` (regions) are one
family `LTm S Γ L P`, where the computation type `P` is a label type or `R`.  Values are the pure
terms of λ_iter.

The stoup `k : L` is not a de Bruijn variable: there is exactly one, so it is an index of the
family.  Value variables are de Bruijn indices into `Γ`, as in λ_iter.
-/

namespace SSA

/-- Label types `L, M ::= A ⇒ R | L & M | ⊤`. -/
inductive LTy (B : Type) : Type
  | arr : Ty B → LTy B
  | prod : LTy B → LTy B → LTy B
  | top : LTy B

/-- Computation types of λ_lab: a label type, or the answer type `R`. -/
inductive CTy (B : Type) : Type
  | lab : LTy B → CTy B
  | reg : CTy B

/-- Erasure `|L|` of a label type to the data type of its tags (notes §4.3). -/
@[reducible]
def LTy.erase {B : Type} : LTy B → Ty B
  | .arr A => A
  | .prod L M => .sum L.erase M.erase
  | .top => .zero

variable {S : Sig}

/-- Label types over the base types of `S`. -/
abbrev Sig.LTy (S : Sig) := SSA.LTy S.Base

/-- Computation types over the base types of `S`. -/
abbrev Sig.CTy (S : Sig) := SSA.CTy S.Base

/-- `LTm S Γ L P` is the set of derivations of `Γ | k : L ⊢ t : P`. -/
inductive LTm (S : Sig) : Ctx S → S.LTy → S.CTy → Type
  /- label terms -/
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : LTm S Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} : LTm S Γ L (.lab (.prod M₁ M₂)) → LTm S Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} : LTm S Γ L (.lab (.prod M₁ M₂)) → LTm S Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      LTm S Γ L (.lab M₁) → LTm S Γ L (.lab M₂) → LTm S Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : LTm S Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : LTm S (A :: Γ) L .reg → LTm S Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      LTm S Γ L (.lab L') → LTm S Γ (.prod L' M) (.lab M) → LTm S Γ L (.lab M)
  /- regions -/
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      LTm S Γ L (.lab (.arr A)) → Tm S .pure Γ A → LTm S Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → LTm S (A :: Γ) L .reg → LTm S Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → LTm S (S.etrg f :: Γ) L .reg → LTm S Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → LTm S (B :: A :: Γ) L .reg → LTm S Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → LTm S (A :: Γ) L .reg → LTm S (B :: Γ) L .reg → LTm S Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → LTm S Γ L .reg
  /- both -/
  /-- the stoup let `let k' = t; u`, for `u` a label term or a region -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      LTm S Γ L (.lab M) → LTm S Γ M P → LTm S Γ L P

/-- Label terms `Γ | k : L ⊢ t : M`. -/
abbrev Lbl (S : Sig) (Γ : Ctx S) (L M : S.LTy) : Type := LTm S Γ L (.lab M)

/-- Regions `Γ | k : L ⊢ r : R`. -/
abbrev Reg (S : Sig) (Γ : Ctx S) (L : S.LTy) : Type := LTm S Γ L .reg

namespace LTm

/-! ## Renaming and substitution of value variables -/

/-- Rename the value variables. -/
def ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) : LTm S Γ L P → LTm S Δ L P
  | .stoup => .stoup
  | .fst t => .fst (t.ren ρ)
  | .snd t => .snd (t.ren ρ)
  | .pair t s => .pair (t.ren ρ) (s.ren ρ)
  | .top => .top
  | .lam r => .lam (r.ren ρ.lift)
  | .fix s t => .fix (s.ren ρ) (t.ren ρ)
  | .app t v => .app (t.ren ρ) (v.ren ρ)
  | .let_ v r => .let_ (v.ren ρ) (r.ren ρ.lift)
  | .op f v r => .op f (v.ren ρ) (r.ren ρ.lift)
  | .letpair v r => .letpair (v.ren ρ) (r.ren ρ.lift.lift)
  | .case v r₁ r₂ => .case (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | .abort v => .abort (v.ren ρ)
  | .slet t u => .slet (t.ren ρ) (u.ren ρ)

/-- Weaken by one value variable. -/
abbrev wk {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {B : S.Ty} (t : LTm S Γ L P) : LTm S (B :: Γ) L P :=
  t.ren Ren.wk

/-- Weaken by one value variable, under one binder. -/
abbrev wk₁ {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {B C : S.Ty} (t : LTm S (B :: Γ) L P) :
    LTm S (B :: C :: Γ) L P :=
  t.ren Ren.wk.lift

/-- Substitute pure terms for the value variables. -/
def subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) : LTm S Γ L P → LTm S Δ L P
  | .stoup => .stoup
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)
  | .pair t s => .pair (t.subst σ) (s.subst σ)
  | .top => .top
  | .lam r => .lam (r.subst σ.lift)
  | .fix s t => .fix (s.subst σ) (t.subst σ)
  | .app t v => .app (t.subst σ) (v.subst σ)
  | .let_ v r => .let_ (v.subst σ) (r.subst σ.lift)
  | .op f v r => .op f (v.subst σ) (r.subst σ.lift)
  | .letpair v r => .letpair (v.subst σ) (r.subst σ.lift.lift)
  | .case v r₁ r₂ => .case (v.subst σ) (r₁.subst σ.lift) (r₂.subst σ.lift)
  | .abort v => .abort (v.subst σ)
  | .slet t u => .slet (t.subst σ) (u.subst σ)

/-- `e[v/x]` -/
abbrev subst₁ {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty} (e : LTm S (A :: Γ) L P)
    (v : Tm S .pure Γ A) : LTm S Γ L P :=
  e.subst ((Subst.id Γ).cons v)

/-- `e[v/x, w/y]` -/
abbrev subst₂ {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A B : S.Ty} (e : LTm S (B :: A :: Γ) L P)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) : LTm S Γ L P :=
  e.subst (((Subst.id Γ).cons v).cons w)

/-- `e[h/x']` where `h` mentions a new newest variable. -/
abbrev substTop {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A A' : S.Ty} (e : LTm S (A' :: Γ) L P)
    (h : Tm S .pure (A :: Γ) A') : LTm S (A :: Γ) L P :=
  e.subst (Subst.wk.cons h)

/-! ## Substitution for the stoup -/

/-- `u[θ/k]`: replace the stoup variable of `u` by the label term `θ`.

`fix` and the stoup let rebind the stoup, so the substitution does not enter their bodies. -/
def ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} : LTm S Γ L P → Lbl S Γ L₀ L → LTm S Γ L₀ P
  | .stoup, θ => θ
  | .fst t, θ => .fst (t.ssubst θ)
  | .snd t, θ => .snd (t.ssubst θ)
  | .pair t s, θ => .pair (t.ssubst θ) (s.ssubst θ)
  | .top, _ => .top
  | .lam r, θ => .lam (r.ssubst θ.wk)
  | .fix s t, θ => .fix (s.ssubst θ) t
  | .app t v, θ => .app (t.ssubst θ) v
  | .let_ v r, θ => .let_ v (r.ssubst θ.wk)
  | .op f v r, θ => .op f v (r.ssubst θ.wk)
  | .letpair v r, θ => .letpair v (r.ssubst θ.wk.wk)
  | .case v r₁ r₂, θ => .case v (r₁.ssubst θ.wk) (r₂.ssubst θ.wk)
  | .abort v, _ => .abort v
  | .slet t u, θ => .slet (t.ssubst θ) u

/-! ## Purity -/

/-- A label term or region is pure when it contains no instruction and no `fix`. -/
inductive Pure : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → Prop
  | stoup {Γ : Ctx S} {L : S.LTy} : Pure (stoup : LTm S Γ L (.lab L))
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : LTm S Γ L (.lab (.prod M₁ M₂))} : Pure t → Pure (fst t)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : LTm S Γ L (.lab (.prod M₁ M₂))} : Pure t → Pure (snd t)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} {t : LTm S Γ L (.lab M₁)} {s : LTm S Γ L (.lab M₂)} :
      Pure t → Pure s → Pure (pair t s)
  | top {Γ : Ctx S} {L : S.LTy} : Pure (top : LTm S Γ L (.lab .top))
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {r : LTm S (A :: Γ) L .reg} : Pure r → Pure (lam r)
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} {t : LTm S Γ L (.lab (.arr A))} (v : Tm S .pure Γ A) :
      Pure t → Pure (app t v)
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} (v : Tm S .pure Γ A) {r : LTm S (A :: Γ) L .reg} :
      Pure r → Pure (let_ v r)
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.prod A B))
      {r : LTm S (B :: A :: Γ) L .reg} : Pure r → Pure (letpair v r)
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
      {r₁ : LTm S (A :: Γ) L .reg} {r₂ : LTm S (B :: Γ) L .reg} :
      Pure r₁ → Pure r₂ → Pure (case v r₁ r₂)
  | abort {Γ : Ctx S} {L : S.LTy} (v : Tm S .pure Γ .zero) : Pure (abort (L := L) v)
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {t : LTm S Γ L (.lab M)} {u : LTm S Γ M P} :
      Pure t → Pure u → Pure (slet t u)

end LTm

end SSA
