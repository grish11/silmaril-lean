module

public import Silmaril.SSA.FixIgnores.Thms
import Silmaril.Proofs.SSA.ResetReflection.Entry

/-! The domain and inverse frame property of Neel Krishnaswami's precise reset. -/

public section

namespace SSA.ResetReflection

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hq : Precise Q)
  {γ : I.env Γ} {x z : I.ty A} {w v g : W} {B : Finset 𝔸}

include h1 hq in
/-- At either endpoint of a concrete reset, exactly the same frames support P ∗ Q. -/
theorem frame_iff (ex : I.M.Exits ((entry Q).den γ x) w B z v) :
    I.M.SimGood ((inv P Q).post γ) g x w ↔ I.M.SimGood ((inv P Q).post γ) g z v :=
  Proofs.frame_iff h1 hq ex

include he hi h1 h2 hq

/-- The exact nonfaulting domain, even without a precondition on the remainder. -/
theorem safe_iff : ¬ I.M.Faults ((entry Q).den γ x) w ↔ w ∈ (inv .top Q).at γ x :=
  Proofs.safe_iff he hi h1 h2 hq

/-- A safe reset has an exit avoiding any finite set of forbidden names. -/
theorem exit_of_safe (nf : ¬ I.M.Faults ((entry Q).den γ x) w) (D : Finset 𝔸) :
    ∃ B v, Disjoint B D ∧ I.M.Exits ((entry Q).den γ x) w B x v :=
  Proofs.exit_of_safe he hi h1 h2 hq nf D

end SSA.ResetReflection
