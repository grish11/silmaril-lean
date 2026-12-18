module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Side.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Alpha

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2Alpha
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem i2a_isHeld_smul (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld :=
  proof_i2a_isHeld_smul π e

theorem i2a_lk {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {en : Fml × LockE (Part 𝔸 W Fml)} (he : r.2.1.lk.val ℓ = some en)
    (hfr : en.2.isHeld = false) :
    (∃ ℓ' ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
      θ⁻¹ (bdPerm pre ℓ') = ℓ) ∨ l.2.1.lk.val (θ ℓ) = some (θ • en) :=
  proof_i2a_lk hat he hfr

theorem i2a_th {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {a : 𝔸} {Q : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.th.val a = some (Q, .stopped p)) :
    (∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ θ⁻¹ (bdPerm pre a₀) = a) ∨
      l.2.1.th.val (θ a) = some (θ • ((Q, .stopped p) : Fml × ThrE (Part 𝔸 W Fml))) :=
  proof_i2a_th hat he

theorem i2a_step_lk {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : LzStepTo M sem E₀ G Rs F T V sn a b) {m : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.lk.val m = some (R, .free p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.lk.val m = a.2.1.lk.val m :=
  proof_i2a_step_lk h he hn hns

theorem i2a_step_th {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : LzStepTo M sem E₀ G Rs F T V sn a b) {m : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.th.val m = some (Q, .stopped p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.th.val m = a.2.1.th.val m :=
  proof_i2a_step_th h he hn hns

theorem i2a_chain_lk {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) → Prop}
    (hP : ∀ a b, P a b → LzStepTo M sem E₀ G Rs F T V sn a b)
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : Relation.ReflTransGen P a b) {m : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.lk.val m = some (R, .free p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.lk.val m = a.2.1.lk.val m :=
  proof_i2a_chain_lk hP h he hn hns

theorem i2a_chain_th {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) → Prop}
    (hP : ∀ a b, P a b → LzStepTo M sem E₀ G Rs F T V sn a b)
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : Relation.ReflTransGen P a b) {m : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.th.val m = some (Q, .stopped p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.th.val m = a.2.1.th.val m :=
  proof_i2a_chain_th hP h he hn hns

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem i2AlphaOk : I2AlphaOk sem M own G c τ :=
  proof_i2AlphaOk

end

end SSA.V7f394f5c.SC.Pool
