module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdShareD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem shD_join_left {a b c : Part 𝔸 W Fml} (h : Join a b c) {n : 𝔸}
    (ha : (a.2.2.1.val n).isSome) : (c.2.2.1.val n).isSome :=
  proof_shD_join_left h ha

theorem shD_join_right {a b c : Part 𝔸 W Fml} (h : Join a b c) {n : 𝔸}
    (hb : (b.2.2.1.val n).isSome) : (c.2.2.1.val n).isSome :=
  proof_shD_join_right h hb

theorem shD_cell_self {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : (p.2.2.1.val ℓ).isSome :=
  proof_shD_cell_self h

theorem shD_of_join_cell {p₀ p : Part 𝔸 W Fml} {ℓ n : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) (hn : n ≠ ℓ) (hp : (p.2.2.1.val n).isSome) :
    (p₀.2.2.1.val n).isSome :=
  proof_shD_of_join_cell h hn hp

theorem shD_of_join_hdl {p₀ p : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (h : Join p₀ (hdl W a Q) p) (n : 𝔸) (hp : (p.2.2.1.val n).isSome) :
    (p₀.2.2.1.val n).isSome :=
  proof_shD_of_join_hdl h n hp

theorem shD_acq_cells {p₀ p p₁ r pa : Part 𝔸 W Fml} {ℓ : 𝔸} {cl cl' : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) p) (hj₁ : Join p₀ (cell W ℓ cl') p₁) (hj' : Join p₁ r pa)
    (m : 𝔸) (hm : (p.2.2.1.val m).isSome ∨ (r.2.2.1.val m).isSome) : (pa.2.2.1.val m).isSome :=
  proof_shD_acq_cells hj hj₁ hj' m hm

theorem shD_joinT_cells {p₀ p p' q : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ q p')
    (m : 𝔸) (hm : (p.2.2.1.val m).isSome ∨ (q.2.2.1.val m).isSome) : (p'.2.2.1.val m).isSome :=
  proof_shD_joinT_cells hj hj' m hm

theorem shD_des_cells {p₀ p p' r : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (hj : Join p₀ (cell W ℓ cl) p) (hj' : Join p₀ r p') (m : 𝔸) (hmℓ : m ≠ ℓ)
    (hm : (p.2.2.1.val m).isSome ∨ (r.2.2.1.val m).isSome) : (p'.2.2.1.val m).isSome :=
  proof_shD_des_cells hj hj' m hmℓ hm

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

end SSA.V76b54c82.SC.Pool
