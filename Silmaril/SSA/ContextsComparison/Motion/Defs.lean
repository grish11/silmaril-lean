module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongLocal.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms

/-! # Action motion in Neel Krishnaswami's concurrent §4.8 -/

@[expose] public section

namespace SSA.ContextsComparison.Motion

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- A step from a safe part cannot enable a previously incompatible frame.
This interprets the no-free guard in terms of separation alone. -/
def NoFree (M : Machine 𝔸 S W) (a : S.Act) : Prop :=
  ∀ h g w B x w' h', M.step a h ≠ none → Join h g w →
    M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
    ∀ r, (∃ v, Join h' r v) → ∃ v, Join h r v

end SSA.ContextsComparison.Motion
