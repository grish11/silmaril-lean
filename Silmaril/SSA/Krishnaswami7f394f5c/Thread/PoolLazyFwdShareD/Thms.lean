module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareD

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareD
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem shD_priv_mono {σ : Cfg 𝔸 S W Fml X} {P P' : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) (hP : P ⊆ P') (g' : Part 𝔸 W Fml) : ShClause σ P' g' :=
  proof_shD_priv_mono h hP g'

theorem shD_setRest_join {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {k r' : Part 𝔸 W Fml} (hj : Join σ.rest k r') (g' : Part 𝔸 W Fml) :
    ShClause (σ.setRest r') P g' :=
  proof_shD_setRest_join h hj g'

theorem shD_setThr_of {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), σ.lk.val ℓ = some (R, .free r) → ℓ ∉ P →
      ((σ.part g (.thr t)).2.2.1.val ℓ).isSome → (p.2.2.1.val ℓ).isSome)
    (g' : Part 𝔸 W Fml) : ShClause (σ.setThr t c p) P g' :=
  proof_shD_setThr_of h hp g'

theorem shD_lkIns_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {n t : 𝔸} {R₁ : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.lock n)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.lkIns n (R₁, .held))).setThr t c p) P g' :=
  proof_shD_lkIns_setThr h hp g'

theorem shD_lkDel_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {n t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, m ≠ n → ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.lock n)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.lkDel n)).setThr t c p) P g' :=
  proof_shD_lkDel_setThr h hp g'

theorem shD_thDel_setThr {σ : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {g : Part 𝔸 W Fml}
    (h : ShClause σ P g) {a t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hp : ∀ m : 𝔸, ((σ.part g (.thr t)).2.2.1.val m).isSome ∨
      ((σ.part g (.ent a)).2.2.1.val m).isSome → (p.2.2.1.val m).isSome)
    (g' : Part 𝔸 W Fml) :
    ShClause ((σ.withTbl (σ.toTbl.thDel a)).setThr t c p) P g' :=
  proof_shD_thDel_setThr h hp g'

end

end SSA.V7f394f5c.SC.Pool
