module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvMakeD.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvOld.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMake
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (fmk_quiet_of_make)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdEnvOldMakeOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdEnvOldMakeOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hm hq hlb hacc hMv hF hB _hck hgv
    _hJ _ho _hp _ho' hfr
  by_cases hst : q.1.pool = FMap.empty
  · exact fmk_start E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat
      hfit hl hm hq hlb hacc hMv hF hB hgv hst
  · have hq0 := fmk_quiet_of_make hlb hfr
    subst hq0
    exact fwdMoveTo_of_W (fwdFlushOk E own G Rs F τz d Jr) H
      (fmk_after E own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N lb z l acc hat.toFwdAtW
        hfit hl hm hlb hacc hMv hF hB hst)

end

end SSA.V7f394f5c.SC.Pool
