module

public import Silmaril.SSA.AddressSimulation.Insert.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Factor

/-! Factor the entry havoc in Neel Krishnaswami's base proof system.
The two factors have different entry invariants. -/

public section

namespace SSA.AddressSimulation

open Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

include g hq in
/-- The simulator alone is total. Its effect contains exhale but no inhale. -/
theorem erase_total :
    Der Sg E (.lab .tot ((rest P).set Fx.one) (erase Q .stoup)
      ((inv P Q).set (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)))) :=
  Proofs.erase_total g hq

include g hq hA in
theorem erase_typed {m : Mode} (d : Der Sg E (.lab m L u (rest P))) :
    Der Sg E (.lab m L (erase Q u) (inv P Q)) :=
  Proofs.erase_typed g hq hA d

include g hA in
theorem refill_typed (d : Der Sg E (.lab .part L u (inv P Q))) :
    Der Sg E (.lab .part L (refill Q u) (rest P)) :=
  Proofs.refill_typed g hA d

include g hq hA in
/-- Contract the change to the smaller invariant followed by the refill. -/
theorem factor (d : Der Sg E (.lab .part L u (inv P Q))) :
    Der Sg E (.eqLab L (erase Q (refill Q u)) (hv Q u) (inv P Q)) :=
  Proofs.factor g hq hA d

end SSA.AddressSimulation
