module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageFirst

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFirst
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LibSt.noFree RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem LFirst.fwd_start {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'} (H : UnifHypR M sem J J' sd c c' τ)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q}
    (hLz : (Env.lazyOf M sem E G Rs F).Named D)
    (hGo : (Env.goOn M sem E F (Tree.go c)).Named D)
    (hsdG : sd ⊆ G) (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ J D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hconf : ∃ s₀ : Finset 𝔸,
      Supports (↑s₀ : Set 𝔸) (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
      Disjoint s₀ o.free)
    {R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q → Prop}
    (hstart : ∀ (D : Finset 𝔸) (σr : Cfg 𝔸 S W Fml (Y ⊕ A)) (σ : Cfg 𝔸 S W Fml (Y ⊕ A'))
        (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
      RoundPool (Sum.map id τ) σr σ → σr.toTbl = σ.toTbl →
      PreStart M sem E G Rs F D σ g (LibSt.noFree o) sn →
      Known (Env.lazyOf M sem E G Rs F) D σ (Sum.inl (LzSt.start S Y g o sn)) →
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧
        Disjoint s o.free) →
      Disjoint (tkn g) o.free → Disjoint G o.free →
      Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) o.free →
      (∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) o.free) → o.free ⊆ sn → Fits sem σ g →
      g = (Env.liberal M sem E F).part o →
      Known (Env.goOn M sem E F (Tree.go c)) D σr
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o) →
      StageOk M sem J sd G c c' τ D σr g o →
      R 1 [] ⟨∅⟩ (LzSt.start S Y g o sn)
        (D, σr, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
        (D, σ, Sum.inl (LzSt.start S Y g o sn))) :
    R 1 [] ⟨∅⟩ (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)
      (D, Cfg.one T t (c a) p ot,
        ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y),
          (Env.liberal M sem E F).part o, o))
      (D, Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p ot,
        Sum.inl (LzSt.start S Y ((Env.liberal M sem E F).part o) o D)) :=
  LFirst.proof_fwd_start H hLz hGo hsdG hF hm ha hconf hstart

end

end SSA.V76b54c82.SC.Pool
