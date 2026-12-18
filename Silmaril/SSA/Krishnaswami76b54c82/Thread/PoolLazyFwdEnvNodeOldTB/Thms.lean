module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTB.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrJoinD.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldTB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldTB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem fot_slot_tkn_thdel {X : Type u} {σ : Cfg 𝔸 S W Fml X} {n : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} {g g' : Part 𝔸 W Fml} (hn : σ.th.val n = some e)
    (hg : tkn g' ⊆ tkn g ∪ tkn e.2.part) :
    ∀ i ∈ (σ.withTbl (σ.toTbl.thDel n)).slots, i ∈ σ.slots ∧
      tkn ((σ.withTbl (σ.toTbl.thDel n)).part g' i) ⊆
        tkn (σ.part g i) ∪ tkn (σ.part g .env) ∪ tkn (σ.part g (.ent n)) :=
  proof_fot_slot_tkn_thdel hn hg

theorem fotJoin (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonLblOk fotIsJoin M sem E own G Rs F τz d Jr :=
  proof_fotJoin E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
