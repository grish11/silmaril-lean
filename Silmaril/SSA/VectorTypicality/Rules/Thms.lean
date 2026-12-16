module

public import Silmaril.SSA.VectorTypicality.Continuation.Thms
public import Silmaril.SSA.VectorTypicality.Embedding.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Rules

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Discharge the entire region-equation slot using the vector semantics. -/
theorem instance_valid {l : sig.LTy} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
    (h : Instance L r s P) : EqReg L r s P :=
  Proofs.instance_valid h

/-- All judgements of the extended system are sound on the original
standard model, including recursive terms and substitutions. -/
theorem sound {j : Judg (model N) (effects N)}
    (h : Der (vectorSpecs N) (effects N) j) : j.Valid :=
  Proofs.sound h

theorem star_emp (P : Assn (model N) Γ) : P.star .emp = P :=
  Proofs.star_emp P

/-- Apply the written rule in the original judgement via its substitution
and frame rule, with the identity substitution and empty frame. -/
theorem derive {l : sig.LTy} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
    (h : Instance L r s P) : Der (vectorSpecs N) (effects N) (.eqReg L r s P) :=
  Proofs.derive h

end SSA.VectorTypicality
