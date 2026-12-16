module

public import Silmaril.SSA.RuleCorrespondence.HeapRules
public import Silmaril.SSA.ResourceLaws.Write.Thms
public import Silmaril.SSA.RuleCorrespondence.Prefix
import Silmaril.Proofs.SSA.RuleCorrespondence.Heap

/-!
# Validity of the sequential heap schemas

New specialization of Neel Krishnaswami's *ssa-v2*, `Ref.Der.sound`.
The shared prefix decompositions adapt his `Std.agreeAt_ax` to the base
syntax. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RuleCorrespondence

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {L : LTyR (model 𝔸) Γ k} {r s : RTm (model 𝔸) Γ k .reg} {P : Assn (model 𝔸) Γ}

/-- The conclusions include both framed triples. Equations compare all
nominal returns and possible divergence in each fixed frame. -/
theorem heap_valid (he : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    EqReg L r s P :=
  Proofs.heap_valid he hr hs

/-- Every derivation using the sequential heap schemas is valid, in both modes,
with no restrictions on the structural rules or equation-based effects. -/
theorem base_sound {E : EffAlg (model 𝔸)} {j : Judg (model 𝔸) E}
    (h : Der (baseSpecs 𝔸) E j) : j.Valid :=
  Proofs.base_sound h

end SSA.RuleCorrespondence
