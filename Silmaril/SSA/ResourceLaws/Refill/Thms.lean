module

public import Silmaril.SSA.FixIgnores.Thms
public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Refill

/-! Neel Krishnaswami's λ_lab with assertions, theory §§5.2–5.4 and 8.4.
New proofs for the original ghost machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Exactly when a nominal inhale can step, even if compatible parts mention old names. -/
theorem inhale_iff (h2 : NomSepAlg.W2 𝔸 W) (F : Fam 𝔸 X W) (w : W) :
    (inhaleSet F w).Nonempty ↔ ∃ x p, p ∈ F.sat x ∧ ∃ v, Join w p v :=
  Proofs.inhale_iff h2 F w

/-- Room is necessary and sufficient for a nonempty refill at every possible remainder. -/
theorem room_iff (h2 : NomSepAlg.W2 𝔸 W) (P : Assn I Γ) (Q : Assn I (A :: Γ)) :
    P.Room Q ↔ ∀ γ p, p ∈ P.sat γ → ∀ g w, Join g p w → (inhaleSet (Q.fam γ) g).Nonempty :=
  Proofs.room_iff h2 P Q

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)
  (h2 : NomSepAlg.W2 𝔸 W) {P Q R : Assn I Γ} (γ : I.env Γ)

include he hi h1 h2 in
/-- Availability only at the remainder suffices. The private names of the refill vanish. -/
theorem cancel_at (hq : Precise Q) {g : W}
    (room : ∃ q ∈ Q.sat γ, ∃ w, Join g q w) {r : I.T X} {d : Finset 𝔸}
    (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
      (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) g = I.M.out r g :=
  Proofs.cancel_at he hi h1 h2 γ hq room hr

end SSA.ResourceLaws
