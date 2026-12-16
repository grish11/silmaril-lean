module

public import Silmaril.SSA.PowersetFlowcharts.Contracts.Defs
public import Silmaril.SSA.PowersetFlowcharts.Thms
import Silmaril.Proofs.SSA.PowersetFlowcharts.Contracts

/-! # From arbitrary contracts to freely varying actions

New comparisons for Neel Krishnaswami's powerset question C3.
See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.PowersetFlowcharts

open _root_.SSA AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)
  (a : Actions C) (k : Contracts C) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

/-- Reindexing neither forgets nor adds a possible input. -/
theorem inputs_bijective (Γ : Ctx S) : Function.Bijective (inputs C (Γ := Γ) a k) :=
  Proofs.inputs_bijective C a k Γ

/-- Contract changes are invisible to execution, also through nested fixes. -/
theorem run_interpret (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :
    (interpret C a k).run t (inputs C a k γ) x = read C a t γ x :=
  Proofs.run_interpret C a k t γ x

variable {C a k} {F : Set S.EOp} {t s : LTm S Γ L P}
  {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
  (v : ∀ f ∉ F, ∀ z i, Triple ((C.contract f z).pre i) (C.impl.eop f z)
    ((C.contract f z).post i))

include v

/-- One choice of specifications admits every implementation of the
selected symbols. Validity of the fixed instructions suffices. -/
theorem unrestricted_valid
    (ha : ∀ f ∉ F, a f = C.impl.eop f) : (interpret C a (unrestricted C F)).Valid :=
  Proofs.unrestricted_valid v ha

/-- Varying both implementations and valid specifications amounts to
varying implementations freely. No restriction on the syntax is needed here. -/
theorem varying_iff : Varying C F t s W R ↔ Universal C F t s W R :=
  Proofs.varying_iff v

/-- Derive a universally valid equation at the original contract
assignment, even if its ghost types depend on instruction inputs. -/
theorem varying_proves (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (h : Varying C F t s W R) : C.Proves C.noSchemas false t s W R :=
  universal_proves ht hs ((varying_iff v).mp h)

end Silmaril.SSA.PowersetFlowcharts
