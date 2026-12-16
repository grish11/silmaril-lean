module

public import Silmaril.SSA.RuleCorrespondence.Heap
public import Silmaril.SSA.BaseStructure.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Derived

/-!
# Using the base heap equations

New derivations for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md`
§1.9. See `NOTICES/KrishnaswamiSSA`. Store elimination needs an
equation for the continuation under **all** contents and the same frame.
-/

public section

namespace SSA.RuleCorrespondence

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k}
  {r s : RTm (model 𝔸) Γ k .reg} {P F : Assn (model 𝔸) Γ}

/-- The unframed instance of the actual substitution-and-frame axiom rule. -/
theorem apply_rule (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) :=
  Proofs.apply_rule h hr hs

/-- Syntactic endpoint typings discharge the two semantic typing requirements. -/
theorem derive {m n : Mode} {a b : E.E Γ} (h : HeapRule P r s)
    (hr : Der (baseSpecs 𝔸) E (.reg m L r P a))
    (hs : Der (baseSpecs 𝔸) E (.reg n L s P b)) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) :=
  Proofs.derive h hr hs

variable {l : Tm sig .pure Γ (.base .loc)} (v : Tm sig .pure Γ (.base .val))

/-- Eliminate a dead store at an arbitrary typed stoup. Substitution laws
are used only to weaken the hypothesis by a name-free unit variable. -/
theorem dead_store (eff : BaseStructure.EffectSubst E)
    (h : Der (baseSpecs 𝔸) E (.eqReg L r (RTm.havoc (ptAny l) r) ((ptAny l).star F))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((ptAny l).star F)) :=
  Proofs.dead_store v eff h

end SSA.RuleCorrespondence
