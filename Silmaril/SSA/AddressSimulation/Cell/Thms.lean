module

public import Silmaril.SSA.AddressSimulation.Loop.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived

import Silmaril.Proofs.SSA.AddressSimulation.Cell

/-! Discharge the removal premise by Krishnaswami's validated free/exhale
and havoc/free heap schemas. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AddressSimulation

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores
open SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {E : EffAlg (model N)} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}

/-- A refill of one mutable cell disappears when the next step
removes the cell. One typing of the arbitrary continuation suffices. -/
theorem discard_cell (g : EffectSubst E) (a : Tm sig .pure Γ (.base .loc))
    {P : Assn (model N) Γ} {ε : E.E Γ} {r : RTm (model N) Γ l .reg}
    (h : Der (baseSpecs N) E (.reg .part L r P ε)) :
    Der (baseSpecs N) E (.eqReg L
      (RTm.havoc (ptAny a) (.exhale .unit (ptAny a).wk r.wk))
      (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a))) :=
  Proofs.discard_cell g a h

variable {P : Assn (model N) (A :: Γ)}
  (a : Tm sig .pure (A :: Γ) (.base .loc))
  (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)

/-- Discharge local cancellation in the full validated heap theory. -/
theorem cell_absorbs (g : EffectSubst E) :
    Der (baseSpecs N) E (.eqLab (rest P)
      (hv (ptAny a) (remove (ptAny a) .stoup)) (remove (ptAny a) .stoup) (inv P (ptAny a))) :=
  Proofs.cell_absorbs a g

/-- The smaller signature of ResetSimulation also suffices for an
argument with arbitrary support. Its tail is typed under the empty table. -/
theorem free_absorbs :
    Der (Cell.signature N) (HeapTypicality.effects N) (.eqLab (rest P)
      (hv (ptAny a) (remove (ptAny a) .stoup)) (remove (ptAny a) .stoup) (inv P (ptAny a))) :=
  Proofs.free_absorbs a

variable {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

include hA in
/-- Derivability of M9 for an arbitrary single mutable cell, including
partial, nondeterministic bodies. No extra signature equations. -/
theorem fix_cell
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (hb : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (inv P (ptAny a))) (onBack (ptAny a) t) (inv P (ptAny a))))
    (hr : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K (rest P)) (t.ssubst (back (ptAny a))) (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) :=
  Proofs.fix_cell a hA hs ht hb hr eq

end SSA.AddressSimulation
