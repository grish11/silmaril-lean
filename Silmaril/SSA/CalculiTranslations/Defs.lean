module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/-!
# Syntax tests for Neel Krishnaswami's sequential calculi

New comparisons for *ssa-v2*, `notes/lambda-iter-and-eec.md` §§1–3, 6 and
`notes/proofs.md` §§0, 6, 7 at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.CalculiTranslations

variable {S : Sig}

/-- A structural test independent of the effect index. Inspect both branches of a case. -/
def effectFree {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ A → Bool
  | .var _ | .unit => true
  | .eop .. | .iter .. => false
  | .pop _ a | .inl a | .inr a | .abort a => effectFree a
  | .let_ a b | .pair a b | .letpair a b => effectFree a && effectFree b
  | .case a b c => effectFree a && (effectFree b && effectFree c)

/-- The first-order data grammar. `U` is itself a linear function type. -/
def isData {B : Type} : EEC.VTy B → Bool
  | .base _ | .unit | .zero => true
  | .prod a b | .sum a b => isData a && isData b
  | .lolli .. => false

/-- The variable at the head of the value context is bound and then ignored. -/
def ignoreMap (S : Sig) (P : EEC.CTy S.Base) :
    EEC.Cmp S [.lolli P P, .lolli P P] (some P) P :=
  .let_ (.var .z) .stoup

/-- η-expansion of the remaining free linear map contains a linear application. -/
def expandMap (S : Sig) (P : EEC.CTy S.Base) : EEC.Val S [.lolli P P] (.lolli P P) :=
  .llam (.lapp (.var .z) .stoup)

/-- Region contexts with at most one occurrence of the supplied region. The
case join and loop body have their own bound stoup. Neither can access the
hole. Renaming and substitution affect only data variables. -/
inductive Affine (L : S.LTy) : {Γ Δ : Ctx S} → (Reg S Γ L → Reg S Δ L) → Prop
  | ren {Γ Δ} (ρ : Ren Γ Δ) : Affine L (fun r => r.ren ρ)
  | subst {Γ Δ} (σ : Subst Γ Δ) : Affine L (fun r => r.subst σ)
  | abort {Γ Δ} (v : Tm S .pure Δ .zero) : Affine L (fun _ : Reg S Γ L => .abort v)
  | bind {Γ A} (v : Tm S .pure Γ A) : Affine L (fun r => .let_ v r)
  | split {Γ A B} (v : Tm S .pure Γ (.prod A B)) : Affine L (fun r => .letpair v r)
  | op {Γ} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) : Affine L (fun r => .op f v r)
  | join {Γ A} (u : Reg S Γ (.arr A)) : Affine L (fun r => .slet (.lam r) u)
  | loop {Γ A B} (u : Lbl S Γ (.prod (.arr B) (.arr A)) (.arr A)) (v : Tm S .pure Γ A) :
      Affine L (fun r => .app (.fix (.lam r) u) v)
  | comp {Γ Δ Θ} {f : Reg S Δ L → Reg S Θ L} {g : Reg S Γ L → Reg S Δ L} :
      Affine L f → Affine L g → Affine L (fun r => f (g r))

/-- Number of syntactic references to the incoming stoup. A stoup let and
a fix rebind it in their second operand. This is not a dynamic jump count. -/
def uses {Γ : Ctx S} {L : S.LTy} {P : S.CTy} : LTm S Γ L P → Nat
  | .stoup => 1
  | .top | .abort _ => 0
  | .fst t | .snd t | .lam t | .app t _ | .slet t _ | .fix t _ => uses t
  | .let_ _ r | .op _ _ r | .letpair _ r => uses r
  | .pair t u | .case _ t u => uses t + uses u

end SSA.CalculiTranslations
