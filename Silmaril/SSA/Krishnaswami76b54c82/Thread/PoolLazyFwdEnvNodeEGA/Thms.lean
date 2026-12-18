module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEG.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrDesB.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEGA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEGA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem feg_slots {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g g' pj : Part 𝔸 W Fml} {j : Slot 𝔸}
    {A : Finset 𝔸} (hs : σ'.slots ⊆ insert j σ.slots)
    (hp : σ'.part g' = Function.update (σ.part g') j pj) (hj : j ≠ Slot.env)
    (hpj : Disjoint (tkn pj) A) (hg' : Disjoint (tkn g') A)
    (hσ : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g' i)) A :=
  proof_feg_slots hs hp hj hpj hg' hσ

theorem feg_names_wait {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸}
    {lab : SSA.Pool.Lbl 𝔸 W Fml} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {acc : Bool}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hbs : BsEnv sem E (q.2.2.pool, q.2.2.prod, q.2.2.env) B N (.node lab) acc
      (q'.2.2.pool, q'.2.2.prod, q'.2.2.env))
    (hne : q.1.pool ≠ FMap.empty) (hag : ∀ a ∈ D, θ a ∈ Dl → θ' a = θ a)
    (hNV : Disjoint (N.map θ'.toEmbedding) (Dl ∪ x.env.free ∪ x.wait ∪ (pre.map Prod.snd).toFinset)) :
    ∀ n ∈ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).names,
      n ∈ (θ' • (MvLbl.node lab : MvLbl 𝔸 W Fml Z)).given ∨ n ∉ x.wait :=
  proof_feg_names_wait H hat hbs hne hag hNV

end

end SSA.V76b54c82.SC.Pool
