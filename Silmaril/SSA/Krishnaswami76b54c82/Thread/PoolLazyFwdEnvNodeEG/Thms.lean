module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEC.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEG

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEG
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt tkn)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

theorem feg_mark_at {ca cc : LCell Fml} {y : Option (LCell Fml)}
    (h : OJoin (some ca) y (some cc)) (hcc : cc.held = false) :
    OJoin (some (ca.setHeld true)) y (some (cc.setHeld true)) :=
  proof_feg_mark_at h hcc

theorem feg_shown_join {P H : Finset 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c)
    (hb : Disjoint (tkn b) P) (hHP : Disjoint H P)
    (ha : ∀ m ∈ H, (a.2.2.1.val m).isSome)
    (hc : ∀ m ∈ H, ∀ cl, c.2.2.1.val m = some cl → cl.held = false) :
    Join (markHeld H (stripTok P a)) b (markHeld H (stripTok P c)) :=
  proof_feg_shown_join h hb hHP ha hc

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem feg_give {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gL gL₁ k z : Part 𝔸 W Fml}
    {P H : Finset 𝔸} (hz : BigJoin (σ.part gL) σ.slots z) (hj : Join gL₁ k gL)
    (hk : Disjoint (tkn k) P) (hHP : Disjoint H P)
    (hsh : ∀ m ∈ H, ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part gL i).2.2.1.val m).isSome)
    (hfr : ∀ m ∈ H, ∀ cl, z.2.2.1.val m = some cl → cl.held = false) :
    ∃ z₁, BigJoin (σ.part gL₁) σ.slots z₁ ∧ Join z₁ k z ∧
      Join (markHeld H (stripTok P z₁)) k (markHeld H (stripTok P z)) :=
  proof_feg_give hz hj hk hHP hsh hfr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem feg_env_put {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g g' k z z' : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (hg : Join g k g') (hz' : Join z k z') :
    BigJoin (σ.part g') σ.slots z' :=
  proof_feg_env_put hz hg hz'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem feg_lib_give {X : Type u} {ρ : Cfg 𝔸 S W Fml X} {gL gL' g g' k : Part 𝔸 W Fml}
    (h : BigJoin (ρ.part gL) ρ.slots g) (h' : BigJoin (ρ.part gL') ρ.slots g')
    (hk : Join g' k g) : Join gL' k gL :=
  proof_feg_lib_give h h' hk

theorem feg_unhold {a b : Part 𝔸 W Fml} {ℓ : 𝔸} {c : LCell Fml}
    (h : Join a (cell W ℓ c) b) : ∃ b', Join a (cell W ℓ (c.setHeld false)) b' :=
  proof_feg_unhold h

theorem feg_two_slots {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {z : Part 𝔸 W Fml} (h : BigJoin f s z) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ w, Join (f i) (f j) w :=
  proof_feg_two_slots h hi hj hij

theorem feg_cell_fml {z : Part 𝔸 W Fml} {ℓ : 𝔸} {c c' : LCell Fml} (h : Sub (cell W ℓ c) z)
    (h' : Sub (cell W ℓ c') z) : c.fml = c'.fml :=
  proof_feg_cell_fml h h'

theorem feg_run_clash {a b w : Part 𝔸 W Fml} (h : Join a b w) {n : 𝔸}
    (ha : n ∈ a.2.2.2.dom) (hb : n ∈ b.2.2.2.dom) : False :=
  proof_feg_run_clash h ha hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {Y : Type u} [Nominal 𝔸 Y]

theorem feg_H_free {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {m : 𝔸}
    (hm : m ∈ (x.pool.lk.dom \ x.priv).filter fun ℓ =>
      (x.pool.lk.val ℓ).map (fun e => e.2.isHeld) = some false) :
    m ∉ x.priv ∧ ∃ R r, x.pool.lk.val m = some (R, .free r) :=
  proof_feg_H_free hm

theorem feg_give_lz {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {gL gL₁ k : Part 𝔸 W Fml}
    (hz : BigJoin (x.pool.part gL) x.pool.slots x.prod) (hj : Join gL₁ k gL)
    (hk : Disjoint (tkn k) x.priv)
    (hsh : ∀ (ℓ : 𝔸) (R : Fml) (r : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free r) →
      ℓ ∉ x.priv → ∃ i ∈ x.pool.slots, i ≠ Slot.env ∧ ((x.pool.part gL i).2.2.1.val ℓ).isSome)
    (hfr : ∀ ℓ R r, x.pool.lk.val ℓ = some (R, .free r) → ℓ ∉ x.priv →
      ∃ cl : LCell Fml, x.prod.2.2.1.val ℓ = some cl ∧ cl.held = false) :
    ∃ p₁, BigJoin (x.pool.part gL₁) x.pool.slots p₁ ∧ Join p₁ k x.prod ∧
      Join (shown ({ x with prod := p₁ })) k (shown x) :=
  proof_feg_give_lz hz hj hk hsh hfr

end

end SSA.V76b54c82.SC.Pool
