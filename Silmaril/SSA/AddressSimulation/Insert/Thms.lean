module

public import Silmaril.SSA.AddressSimulation.Defs

import Silmaril.Proofs.SSA.AddressSimulation.Insert

/-! Apply the base substitution theorem to the recursive exits.
See Neel Krishnaswami's theory §§1.6 and 5.5. -/

public section

namespace SSA.AddressSimulation

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include g hq in
theorem remove_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (rest P))) :
    On Sg E WithoutReplaceInv (.lab .part L (remove Q u) (inv P Q)) :=
  Proofs.remove_insert g hq d

include g hq in
theorem reset_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    On Sg E WithoutReplaceInv (.lab .part L (hv Q u) (inv P Q)) :=
  Proofs.reset_insert g hq d

include g in
theorem refill_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    On Sg E WithoutReplaceInv (.lab .part L (refill Q u) (rest P)) :=
  Proofs.refill_insert g d

end General

end SSA.AddressSimulation
