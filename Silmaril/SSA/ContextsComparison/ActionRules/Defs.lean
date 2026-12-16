module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/-!
# Adding the two action/havoc equations to the standard signature

Neel Krishnaswami’s concurrent equations §4.8. The pinned signature
omits these two schemata. This separate rule family changes neither
the standard model nor the pinned derivability judgement. See
`NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ContextsComparison.ActionRules

open Ref SSA.Std
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The original signature and two explicit schemata. As for all
signature rules, CDer.law requires partial typings of both endpoints. -/
inductive Laws : {Γ : Ctx sig} → {k : sig.LTy} → LTyR (thr 𝔸).parts Γ k →
    CTm (thr 𝔸) Γ k .reg → CTm (thr 𝔸) Γ k .reg → CAssn (thr 𝔸) Γ → Prop
  | pinned {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s t : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ} :
      ax 𝔸 L s t P → Laws L s t P
  | exchange {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {Q : Assn (model 𝔸) Γ} {P : CAssn (thr 𝔸) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
      (e : Tm sig .pure Γ ((specs 𝔸).sp f).G) (r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg) :
      f ≠ .free → (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      P.Entails ((liftA (thr 𝔸) (Q.star (((specs 𝔸).sp f).preAt v e))).star .top) →
      Laws L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r)) P
  | absorb {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {Q : Assn (model 𝔸) Γ} {P : CAssn (thr 𝔸) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
      (e : Tm sig .pure Γ ((specs 𝔸).sp f).G) (r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg) :
      (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      P.Entails ((liftA (thr 𝔸) (Q.star (((specs 𝔸).sp f).preAt v e))).star .top) →
      Laws L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r)) P

end SSA.ContextsComparison.ActionRules
