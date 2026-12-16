module

public import Silmaril.SSA.ContextsComparison.ActionRules.Defs
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.OuterSoundness.Sound

/-! # Inclusion and soundness for the extended signature -/

public section

namespace SSA.ContextsComparison.ActionRules.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Inclusion

variable {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {T : ThrModel I}
  {Sg : Specs I} {𝓔 : CEffAlg T} {X Y : CAx T}
  (inc : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s t : CTm T Γ l .reg}
    {P : CAssn T Γ}, X L s t P → Y L s t P)
include inc

private theorem law_mono {Ty : CJudg T 𝓔 → Prop} {b : Bool}
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s t : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 X Ty b L s t P) : CLaw 𝓔 Y Ty b L s t P := by
  cases h with
  | ax ha => exact .ax (inc ha)
  | _ => rule_by_tag SSA.Ref.CLaw <;> assumption

/-- Enlarging the signature preserves all four derivation forms,
including typing premises hidden inside thread and effect laws. -/
theorem signature_mono {j : CJudg T 𝓔} (h : CDer Sg 𝓔 X j) : CDer Sg 𝓔 Y j := by
  induction h with
  | law law _ _ _ ht hs hr => exact .law (law_mono inc law) ht hs hr
  | _ => rule_by_tag SSA.Ref.CDer <;> assumption

end Inclusion

open SSA.Std

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {s t : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
  {j : CJudg (thr 𝔸) (eff 𝔸)}

/-- A primitive equation is validated at the inner equality. -/
theorem valid_law (h : Laws 𝔸 L s t P) (hs : CValidReg L s P) (ht : CValidReg L t P) :
    TEqAt L s t P := by
  cases h with
  | pinned a => exact teqAt_ax a hs ht
  | exchange e r nf hd pre => exact (Motion.standard_commute nf e hd pre r hs ht).1
  | absorb e r hd pre => exact (Motion.standard_past e hd pre r hs ht).1

/-- All derivations, including uses below congruence and inner effect
transfer, satisfy the interpretation selected by the equation flag. -/
theorem mixed (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) j) :
    j.Sem ((teqEq 𝔸).pick (poolEq 𝔸)) (effSem 𝔸) := by
  exact OuterSoundness.mixed equivariant noInvent Heap.w1 w2 localAct
    (locksPrecise_of_precise thr_precise) specs_valid valid_law h

/-- At either flag, the same derivations interpret equations by
open-pool equality and typings by validity with effects. -/
theorem sound (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) j) :
    j.Sem (fun _ => poolEq 𝔸) (effSem 𝔸) := by
  exact OuterSoundness.sound equivariant noInvent Heap.w1 w2 localAct
    (locksPrecise_of_precise thr_precise) specs_valid valid_law h

end SSA.ContextsComparison.ActionRules.Proofs
