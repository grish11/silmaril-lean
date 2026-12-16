module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Prefix

/-!
# From moving frames to a sequential equation

New bridge for Neel Krishnaswami's *ssa-v2*, `Std.HeapAlong` and
`Ref.Sound`. See `NOTICES/KrishnaswamiSSA`. Agreement along frames does
not compare faults. Moreover, the thread machine rejects some ghost actions.
We discharge these two obligations on the prefix only.
-/

public section

namespace SSA.RuleCorrespondence

open Nom Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c d : I.T X} {w : W} {n sd : Finset 𝔸}

/-- On a fault-free tree of permitted actions the two machines have identical
fixed-frame observations, including possible divergence. -/
theorem base_out (ha : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) c)
    (hn : ¬ I.M.Faults c w) : I.M.out c w = I.Mt.out c w :=
  Proofs.base_out ha hn

/-- A common supported continuation may use any base actions. The two
nonfaulting premises are supplied by the endpoint typings of an equation. -/
theorem bind_agreeNom (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {κ : X → I.T Y}
    (ha : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) c)
    (hb : Machine.Acts (Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) d)
    (hc : Supports (↑n : Set 𝔸) c) (hd : Supports (↑n : Set 𝔸) d)
    (hk : FunSupports (↑sd : Set 𝔸) κ)
    (hl : ¬ I.M.Faults (Tree.bind c κ) w) (hr : ¬ I.M.Faults (Tree.bind d κ) w)
    (he : I.Mt.AgreeNom n c d w) :
    I.M.out (Tree.bind c κ) w = I.M.out (Tree.bind d κ) w :=
  Proofs.bind_agreeNom hE hI hW ha hb hc hd hk hl hr he

end SSA.RuleCorrespondence
