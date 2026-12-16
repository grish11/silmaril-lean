module

public import Silmaril.SSA.ResetSimulation.Cell.Thms

import Silmaril.Proofs.SSA.ResetSimulation.Cut

/-! Apply the base substitution theorem to the recursive exits.
See Neel Krishnaswami's theory §§1.6 and 5.5. -/

public section

namespace SSA.ResetSimulation

section General

open Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

include g hq in
theorem erase_insert (d : On Sg E NoReplace (.lab .part L u (rest P))) :
    On Sg E NoReplace (.lab .part L (erase Q u) (inv P Q)) :=
  Proofs.erase_insert g hq d

include g hq in
theorem reset_insert (d : On Sg E NoReplace (.lab .part L u (inv P Q))) :
    On Sg E NoReplace (.lab .part L (hv Q u) (inv P Q)) :=
  Proofs.reset_insert g hq d

include g hq in
/-- Both back-edge typings follow from substitution on the active stoup.
The loop argument itself can contain names. -/
theorem back_types (f : FrameLaw E) (b : ThenLaws E) (rep : Represents E)
    {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (ht : Scoped Sg E True (.lab .part (.prod K (inv P Q)) t (inv P Q))) :
    Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)) ∧
    Der Sg E (.lab .part (.prod K (rest P)) (onReturn Q t) (inv P Q)) :=
  Proofs.back_types g hq f b rep ht

end General

section Heap

open Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

include hA in
/-- M9 for a single mutable cell and a name-free loop argument. The
scoped typing of the original body supplies both back-edge typings. -/
theorem fix_scoped_cell
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Scoped (baseSpecs N) (HeapTypicality.effects N) True
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) :=
  Proofs.fix_scoped_cell a hA hs ht eq

end Heap

end SSA.ResetSimulation
