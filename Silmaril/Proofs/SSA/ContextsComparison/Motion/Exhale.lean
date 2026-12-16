module

public import Silmaril.SSA.ContextsComparison.Motion.Defs

/-! # Exchange and absorption of havoc along moving frames -/

public section

namespace SSA.ContextsComparison.Motion.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
variable {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] {M : Machine 𝔸 S W}

local notation "G" => ghostSig 𝔸 S El W
local notation "gm" => Machine.withGhostT El M

variable {a : (ghostSig 𝔸 S El W).Act} {i : I} {Q : Fam 𝔸 (El i) W}
  {D : Finset 𝔸} {h p u : W}

private theorem exhale_local (hW : NomSepAlg.W1 𝔸 W) (hd : Q.Determinate) :
    (gm).LocalAct (exhA S i Q) := by
  have eq (w : W) : (gm).step (exhA S i Q) w = (M.withGhost El).step (exhA S i Q) w :=
    withGhostT_step_exhale hd w
  have h := localAct_exhale (M₀ := M) hW hd
  constructor
  · simp only [eq]
    exact h.safe
  · simp only [eq]
    exact h.frame
  · simp only [eq]
    exact h.move

/-- A determinate exhale exchanges with an independent local action,
which may free. When defined the action must always have a response. -/
theorem exchange_exhale (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (two (exhA S i Q) a fun _ y => y) (two a (exhA S i Q) fun y _ => y) h := by
  have nq : supp (exhA S i Q) ⊆ D := by rw [ActSig.supp_act]; exact hQ
  have ne : (gm).step (exhA S i Q) p ≠ none := by
    rw [withGhostT_step_exhale_of hW hd (join_comm (join_emp _)) hp]
    exact Option.some_ne_none _
  refine agreeNom_commute_local hE hI hW (fun _ _ _ => rfl) nq ha hh (exhale_local hW hd)
    la ne ok (join_comm j) (join_emp _) ?_ nb
  intro w O e
  rw [withGhostT_step_exhale hd] at e
  rw [← orFault_eq_some e]
  exact orFault_ne_none (e ▸ Option.some_ne_none O)

end SSA.ContextsComparison.Motion.Proofs
