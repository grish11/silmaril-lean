module

public import Silmaril.SSA.ContextsComparison.ActionRules.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Reindexing and framing the action/havoc equations -/

public section

namespace SSA.ContextsComparison.ActionRules.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem frame_closed : CAx.FrameClosed (Laws 𝔸) := by
  intro Γ l L r r' P F h
  cases h with
  | pinned a => exact .pinned (ax_frameClosed F a)
  | exchange e r nf hd pre => exact .exchange e r nf hd (Assn.star_entails_star_top pre)
  | absorb e r hd pre => exact .absorb e r hd (Assn.star_entails_star_top pre)

theorem subst_closed : CAx.SubstClosed (Laws 𝔸) := by
  intro Γ Δ l L r r' P σ h
  cases h with
  | pinned a => exact .pinned (ax_substClosed σ a)
  | exchange e r nf hd pre =>
    simp only [CTm.subst_havoc, CTm.subst, Assn.substS_wk]
    exact .exchange (e.subst σ) _ nf (fun δ => hd ((model 𝔸).substEnv σ δ))
      (entails_substS_star_top σ (by simp only [csubst]) pre)
  | absorb e r hd pre =>
    simp only [CTm.subst_havoc, CTm.subst, Assn.substS_wk]
    exact .absorb (e.subst σ) _ (fun δ => hd ((model 𝔸).substEnv σ δ))
      (entails_substS_star_top σ (by simp only [csubst]) pre)

end SSA.ContextsComparison.ActionRules.Proofs
