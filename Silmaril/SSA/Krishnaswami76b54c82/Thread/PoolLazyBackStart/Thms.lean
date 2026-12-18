module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOk.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackStart.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackStart

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackStart
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs bdPerm lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInvAt BackStart Env.lazyOf ShownAt)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

theorem BackStart.inv (H : BackHyp M sem E own G) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs F D σ x) :
    BackInvAt M sem E own G Rs F ((D, σ, Sum.inl x), ⟨∅⟩) :=
  BackStart.proof_inv H hS

theorem BackStart.target (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} (hS : BackStart M sem E own G Rs F D σ x)
    (hout : σ.out = FMap.empty) {bs : List (𝔸 × 𝔸)} (hP : PrAt bs x) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (Env.liberal M sem E F) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) :=
  BackStart.proof_target H hdz hFeq hS hout hP

theorem BackStart.target_ok {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
 {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs F D σ x) (hout : σ.out = FMap.empty)
    (hlo : Disjoint σ.pool.dom x.env.pool.out.dom)
    {bs : List (𝔸 × 𝔸)} (hP : PrAt bs x) :
    ∃ x' : LibSt 𝔸 S W Fml Y E.Q,
      LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      Known (Env.liberal M sem E F) (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      LibOk E G x' :=
  BackStart.proof_target_ok H hdz hFeq hS hout hlo hP

theorem back_inf_start (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs (fun _ => False) D σ x)
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E (fun _ => False) dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset) σ'
        x' ∧
      Known (Env.liberal M sem E fun _ => False) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      (sys M sem (Env.liberal M sem E fun _ => False)).Inf
        (D ∪ (bs.map Prod.snd).toFinset, σ', x') :=
  proof_back_inf_start H hdz hS hInf hout hsafe

theorem back_live_start (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs F D σ x)
    (hF : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      F (lzOf v.2.2).env.env)
    (hL : (SSA.V6807f849.Sys.live (sys M sem (Env.lazyOf M sem E G Rs F))).Inf (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1)
    (hsh : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      ShownAt M sem E G Rs F v.2.2) :
    ∃ (bs : List (𝔸 × 𝔸)) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      Known (Env.liberal M sem E F) (D ∪ (bs.map Prod.snd).toFinset) σ' x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf
        (D ∪ (bs.map Prod.snd).toFinset, σ', x') :=
  proof_back_live_start H hdz hFeq hS hF hL hout hsafe hsh

end

end SSA.V76b54c82.SC.Pool
