module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Inhale

/-! # Exchange and absorption of havoc along moving frames -/

public section

namespace SSA.ContextsComparison.Motion

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
variable {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] {M : Machine 𝔸 S W}

local notation "G" => ghostSig 𝔸 S El W
local notation "gm" => Machine.withGhostT El M

variable {a : (ghostSig 𝔸 S El W).Act} {i : I} {Q : Fam 𝔸 (El i) W}
  {D : Finset 𝔸} {h p u : W}

/-- Inhale can cross a local action that never enables an incompatible
frame. The two orders return the action result. No availability or
determinacy assumption is made on the inhaled family. -/
theorem exchange_inhale (hW : NomSepAlg.W1 𝔸 W) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nf : NoFree gm a) (ok : (gm).step a h ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (two (inhA S i Q) a fun _ y => y) (two a (inhA S i Q) fun y _ => y) h :=
  Proofs.exchange_inhale hW hI la nf ok hQ ha hh

end SSA.ContextsComparison.Motion
