module

public import Silmaril.SSA.AddressSimulation.Insert.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Factor

/-! Factor the entry havoc in Neel Krishnaswami's base proof system.
The two factors have different entry invariants. -/

public section

namespace SSA.AddressSimulation

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

include g hq hA in
theorem remove_typed {m : Mode} (d : Der Sg E (.lab m L u (rest P))) :
    Der Sg E (.lab m L (remove Q u) (inv P Q)) :=
  Proofs.remove_typed g hq hA d

include g hA in
theorem refill_typed (d : Der Sg E (.lab .part L u (inv P Q))) :
    Der Sg E (.lab .part L (refill Q u) (rest P)) :=
  Proofs.refill_typed g hA d

end SSA.AddressSimulation
