module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdCont.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvMake.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEGD.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeEJA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeETA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeETB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldGC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldTC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvOldQuiet.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdMoveThr.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdMove
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_feeAfterNodeOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeAfterNodeOk M sem E own G Rs F τz d Jr :=
  feeAfterNodeOk_of_lbl E own G Rs F τz d Jr
    (feeNodeFork E own G Rs F τz d Jr) (feeNodeStop E own G Rs F τz d Jr)
    (feeNodeJoin E own G Rs F τz d Jr) (feeNodeDetach E own G Rs F τz d Jr)
    (feeNodeNewlock E own G Rs F τz d Jr) (feeNodeAcquire E own G Rs F τz d Jr)
    (feeNodeRelease E own G Rs F τz d Jr) (feeNodeDestroy E own G Rs F τz d Jr)

theorem proof_fwdEnvERestOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdEnvERestOk M sem E own G Rs F τz d Jr :=
  fwdEnvERestOk E own G Rs F τz d Jr (feeAfterQuietOk E own G Rs F τz d Jr)
    (proof_feeAfterNodeOk E own G Rs F τz d Jr)

theorem proof_feoAfterNodeOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab) M sem E own G Rs F τz d Jr :=
  feoAfterNodeOk_of E own G Rs F τz d Jr (fonTakeOk E own G Rs F τz d Jr) fonGiveOk

theorem proof_fwdEnvOldAfterOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdEnvOldAfterOk M sem E own G Rs F τz d Jr :=
  fwdEnvOldAfterOk_of (feoAfterQuietOk E own G Rs F τz d Jr) (proof_feoAfterNodeOk E own G Rs F τz d Jr)

theorem proof_fwdEnvOldOk' (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdEnvOldOk M sem E own G Rs F τz d Jr :=
  fwdEnvOldOk E own G Rs F τz d Jr (fwdEnvOldMakeOk E own G Rs F τz d Jr)
    (proof_fwdEnvOldAfterOk E own G Rs F τz d Jr)

theorem proof_fwdMoveEnvOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdMoveEnvOk M sem E own G Rs F τz d Jr :=
  fwdMoveEnvOk_of E own G Rs F τz d Jr (proof_fwdEnvOldOk' E own G Rs F τz d Jr)
    (proof_fwdEnvERestOk' E own G Rs F τz d Jr)

theorem proof_fwdMoveOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdMoveOk M sem E own G Rs F τz d Jr :=
  fwdMoveOk_of (proof_fwdMoveEnvOk E own G Rs F τz d Jr) (fwdMoveThrOk E own G Rs F τz d Jr)
    (fwdMoveContOk E own G Rs F τz d Jr)

end

end SSA.V7f394f5c.SC.Pool
