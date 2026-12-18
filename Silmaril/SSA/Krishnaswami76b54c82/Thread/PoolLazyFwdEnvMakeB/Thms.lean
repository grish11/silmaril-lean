module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyPreKeep.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvMakeB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvMakeB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt.start tkn)
open _root_.SSA.Vc314fd3e.SC.Pool (LibSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

theorem fmk_known_noFree {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (h : Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn))) :
    Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g (LibSt.noFree o) sn)) :=
  proof_fmk_known_noFree h

theorem PreStart.make (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G)
    {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {g g' z : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn)
    (hsn : Supports (↑sn : Set 𝔸) o)
    (hlf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
      Disjoint s o.free)
    (hGf : Disjoint G o.free)
    (hkf : Disjoint (σ.pool.dom ∪ σ.tok.dom ∪ σ.out.dom) o.free) (hzF : Disjoint (tkn z) o.free)
    (hF : FitsAt sem σ g z) (hmv : Move sem σ g l σ' g') (hfit : Fits sem σ' g')
    (hd : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1)) (hrel : LRel NoRes l l₀)
    (hprodg : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
        ((Env.liberal M sem E F).part o'))
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots g')
    (hlib : (Env.liberal M sem E F).move o B N l₀ acc o') (hgv : Disjoint l.given o.free)
    (hK' : Known (Env.lazyOf M sem E G Rs F) (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σ'
      (Sum.inl (LzSt.start S Y g' o' (sn ∪ B ∪ l.names)))) :
    PreStart M sem E G Rs F (D ∪ N ∪ supp (𝔸 := 𝔸) z.1) σ' g' (LibSt.noFree o') (sn ∪ B ∪ l.names) :=
  PreStart.proof_make hW hI hM hN hP hsn hlf hGf hkf hzF hF hmv hfit hd hrel hprodg hlib hgv hK'

end

end SSA.V76b54c82.SC.Pool
