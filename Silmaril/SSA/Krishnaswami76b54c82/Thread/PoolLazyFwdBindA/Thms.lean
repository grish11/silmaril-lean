module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdLoose.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdW.Thms
public import Silmaril.SSA.KrishnaswamiPoolEnvHeap.Thread.PoolEnvHeap.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdBindA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdBindA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem fbd_swap_comm {a b c d : 𝔸} (h1 : c ≠ a) (h2 : c ≠ b) (h3 : d ≠ a) (h4 : d ≠ b) :
    FinPerm.swap a b * FinPerm.swap c d = FinPerm.swap c d * FinPerm.swap a b :=
  proof_fbd_swap_comm h1 h2 h3 h4

omit [Infinite 𝔸] in
theorem fbd_comm {w u : 𝔸} : ∀ L : List (𝔸 × 𝔸),
    (∀ b ∈ L, b = (w, u) ∨ (b.1 ≠ w ∧ b.1 ≠ u ∧ b.2 ≠ w ∧ b.2 ≠ u)) →
    bdPerm L * FinPerm.swap w u = FinPerm.swap w u * bdPerm L :=
  proof_fbd_comm

omit [Infinite 𝔸] in
theorem fbd_bdPerm_erase {w u : 𝔸} : ∀ L : List (𝔸 × 𝔸), (w, u) ∈ L →
    (∀ b ∈ L, b = (w, u) ∨ (b.1 ≠ w ∧ b.1 ≠ u ∧ b.2 ≠ w ∧ b.2 ≠ u)) →
    bdPerm L = bdPerm (L.erase (w, u)) * FinPerm.swap w u :=
  proof_fbd_bdPerm_erase

theorem fbd_tkn_part {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} (h : g'.2 = g.2)
    (i : Slot 𝔸) : tkn (σ.part g' i) = tkn (σ.part g i) :=
  proof_fbd_tkn_part h i

omit [Infinite 𝔸] in
theorem fbd_noFree_bind {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)) (w u : 𝔸) :
    (LzSt.noFree x).bind w u = (SSA.Vc314fd3e.SC.Pool.LzSt.noFree (x.bind w u)) :=
  proof_fbd_noFree_bind x w u

theorem fbd_fresh {Q : Type u} [MulAction (FinPerm 𝔸) Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {pre : List (𝔸 × 𝔸)} {gL gE : Part 𝔸 W Fml}
    (hW : NomSepAlg.W1 𝔸 W) (hI : BackInv (Q := Q) sem own G gh D σ (LzSt.noFree x) gL gE)
    (hfs : x.env.free ⊆ x.seen) (hP : Proph pre x) {w u : 𝔸} (hb : (w, u) ∈ pre) :
    ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ Supports (↑s₀ : Set 𝔸) (LzSt.noFree x) ∧ u ∉ s₀ :=
  proof_fbd_fresh hW hI hfs hP hb

theorem fbd_one {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {w u : 𝔸}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    (hb : (w, u) ∈ pre) (huD : u ∈ Dl) :
    w ∈ x.wait ∧ (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) ∧
    (shown (x.bind w u)).2 = (shown x).2 ∧ (x.bind w u).priv = x.priv ∧
    (x.bind w u).wait ⊆ x.wait ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).pool = bdPerm pre • x.pool ∧
    bdPerm (pre.erase (w, u)) • (x.bind w u).park = bdPerm pre • x.park ∧
    FwdAtW M sem E own G Rs F τz d θ (pre.erase (w, u)) gh (x.bind w u) r
      (Dl, σl, Sum.inl (x.bind w u)) :=
  proof_fbd_one H hat hb huD

end

end SSA.V76b54c82.SC.Pool
