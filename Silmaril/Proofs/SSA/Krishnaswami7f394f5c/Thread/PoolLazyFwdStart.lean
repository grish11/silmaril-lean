module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms
import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStart.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdStart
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

theorem proof_fwdStartOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    FwdStartOk M sem E own G Rs F τz d := by
  intro D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hK
  have old := _root_.SSA.V76b54c82.SC.Pool.fwdStartOk E own G Rs F τz d
    D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hK
  -- The starting lock table is empty. Both strengthened conditions are vacuous.
  refine ⟨{ old.toFwdAtW with cpShare := ⟨fun _ => 0, ?_⟩ }, ?_⟩
  · intro ℓ R r h
    change none = some _ at h
    cases h
  · intro ℓ R p h
    change none = some _ at h
    cases h

end

end SSA.V7f394f5c.SC.Pool
