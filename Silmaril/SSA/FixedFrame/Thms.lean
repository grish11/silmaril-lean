module

public import Silmaril.SSA.FixedFrame.Defs
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
import Silmaril.Proofs.SSA.FixedFrame.Pools

/-!
# Fixed frames and two-thread tests

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md`
§7.4(c,d). See `NOTICES/KrishnaswamiSSA` for attribution and source revision.
-/

public section
universe u
namespace SSA.FixedFrame
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c c' : Tree S.R X} {t t' : Tree S.R Y} {D : Finset 𝔸} {w : W}

/-- Exchange both slots, including the order of the return values under name restriction. -/
theorem PoolAgree.swap (ha : PoolAgree M D c t c' t' w) : PoolAgree M D t c t' c' w :=
  Proofs.swap ha

/-- A scheduler observes the same `out` if the names are known for both pools. -/
theorem PoolAgree.inter (ha : PoolAgree M D c t c' t' w) (𝒮 : M.Sched)
    (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c t w) (g' : Known D c' t' w) :
    M.out (𝒮.inter c t) w = M.out (𝒮.inter c' t') w :=
  Proofs.inter ha 𝒮 hE hI g g'

/-- Krishnaswami's moving-frame congruence implies indistinguishability by every
persistent peer. Here the alternatives themselves need only persistent invariants. -/
theorem beside_of_agreeNom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L L' : Tree S.R X → W → Prop} (hL : M.PersInv L) (hL' : M.PersInv L')
    {h : W} (hc : L c h) (hc' : L' c' h) {s : Finset 𝔸} (ha : M.AgreeNom s c c' h) :
    Beside M s c c' h :=
  Proofs.beside_of_agreeNom hE hI hW hL hL' hc hc' ha

end SSA.FixedFrame
