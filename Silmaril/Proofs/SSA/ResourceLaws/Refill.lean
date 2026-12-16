module

public import Silmaril.SSA.FixIgnores.Thms
public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §§5.2–5.4 and 8.4.
New proofs for the original ghost machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Exactly when a nominal inhale can step, even if compatible parts mention old names. -/
theorem inhale_iff (h2 : NomSepAlg.W2 𝔸 W) (F : Fam 𝔸 X W) (w : W) :
    (inhaleSet F w).Nonempty ↔ ∃ x p, p ∈ F.sat x ∧ ∃ v, Join w p v := by
  constructor
  · rintro ⟨_, x, p, v, hp, j, _⟩
    exact ⟨x, p, hp, v, j⟩
  · rintro ⟨x, p, hp, j⟩
    exact inhaleSet_nonempty h2 F hp j

/-- Room is necessary and sufficient for a nonempty refill at every possible remainder. -/
theorem room_iff (h2 : NomSepAlg.W2 𝔸 W) (P : Assn I Γ) (Q : Assn I (A :: Γ)) :
    P.Room Q ↔ ∀ γ p, p ∈ P.sat γ → ∀ g w, Join g p w → (inhaleSet (Q.fam γ) g).Nonempty := by
  simp only [inhale_iff h2]
  rfl

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)
  (h2 : NomSepAlg.W2 𝔸 W) {P Q R : Assn I Γ} (γ : I.env Γ)

include h1 in
theorem remove_step (hq : Precise Q) {q g w : W} (hq' : q ∈ Q.sat γ) (j : Join g q w) :
    I.M.step (exhA (actSigOf S I.base) (.unit : S.Ty) ((Q.wk (A := .unit)).fam γ)) w =
      some {Res.mk ∅ ((PUnit.unit : I.ty .unit), g)} := by
  change orFault (exhaleSet ((Q.wk (A := .unit)).fam γ) w) = _
  rw [exhaleSet_eq (e := .unit) (hq γ) j hq' h1, orFault_singleton]
  rfl

include he hi h1 in
theorem remove (hq : Precise Q) {q g w : W} (hq' : q ∈ Q.sat γ) (j : Join g q w)
    {r : I.T X} {d : Finset 𝔸} (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) w = I.M.out r g := by
  exact Machine.out_op_bind_uniq (Machine.withGhost_equivariant he)
    (Machine.withGhost_noInvent hi h1) (fun π hπ _ => hr π hπ) (remove_step h1 γ hq hq' j)

include he hi h1 h2 in
/-- Availability only at the remainder suffices. The private names of the refill vanish. -/
theorem cancel_at (hq : Precise Q) {g : W}
    (room : ∃ q ∈ Q.sat γ, ∃ w, Join g q w) {r : I.T X} {d : Finset 𝔸}
    (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
      (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) g = I.M.out r g := by
  obtain ⟨q, hq', w, j⟩ := room
  let pt : RTm I Γ (.arr .unit) .reg :=
    .inhale .unit Q.wk (.exhale .unit Q.wk.wk (RTm.exit .unit))
  have H := outIs_inhaleExhale he hi h1 h2 (P := Q.wk (A := .unit))
    (fun δ => hq δ.1) γ g ⟨.unit, q, hq', w, j⟩
  have e := Machine.out_bind_congr (Machine.withGhost_equivariant he)
    (Machine.withGhost_noInvent hi h1) (pt.supports_den γ) (s' := ∅)
    (fun π _ => Tree.smul_ret π _) (d := fun _ => r) (fun π hπ _ => hr π hπ)
    (H.out_eq (Machine.outIs_ret (PUnit.unit : I.ty .unit) g))
  change I.M.out (((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
    (I.exhale .unit (Q.wk.fam γ)).bind fun _ => Tree.ret (PUnit.unit : I.ty .unit)).bind
      fun _ => r) g = _ at e
  simpa only [Tree.bind_assoc, Tree.ret_bind] using e

end SSA.ResourceLaws.Proofs
