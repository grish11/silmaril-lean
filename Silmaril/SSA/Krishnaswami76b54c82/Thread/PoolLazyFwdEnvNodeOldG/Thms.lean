module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldC.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelD.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldG

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldG
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem fog_markHeld_give {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (ha : ∀ m ∈ H, ∃ c, a.2.2.1.val m = some c ∧ c.held = false)
    (hb : ∀ m ∈ H, ∀ c, b.2.2.1.val m = some c → c.held = false) :
    Join (markHeld H a) e (markHeld H b) :=
  proof_fog_markHeld_give h ha hb

theorem fog_shown_give {P H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (hP : Disjoint (tkn e) P) (hHP : Disjoint H P)
    (ha : ∀ m ∈ H, ∃ c, a.2.2.1.val m = some c ∧ c.held = false)
    (hb : ∀ m ∈ H, ∀ c, b.2.2.1.val m = some c → c.held = false) :
    Join (markHeld H (stripTok P a)) e (markHeld H (stripTok P b)) :=
  proof_fog_shown_give h hP hHP ha hb

theorem fog_sub_some {a b : Part 𝔸 W Fml} (h : Sub a b) {m : 𝔸}
    (ha : (a.2.2.1.val m).isSome) : (b.2.2.1.val m).isSome :=
  proof_fog_sub_some h ha

theorem fog_sub_unheld {a b : Part 𝔸 W Fml} (h : Sub a b) {m : 𝔸}
    (hb : ∀ c, b.2.2.1.val m = some c → c.held = false) :
    ∀ c, a.2.2.1.val m = some c → c.held = false :=
  proof_fog_sub_unheld h hb

theorem fog_rest_share {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {H : Finset 𝔸}
    (hz : BigJoin (σ.part g) σ.slots z)
    (hsh : ∀ m ∈ H, ∃ i ∈ σ.slots, i ≠ Slot.env ∧ ((σ.part g i).2.2.1.val m).isSome)
    (hfree : ∀ m ∈ H, ∀ c, z.2.2.1.val m = some c → c.held = false) :
    ∃ R, BigJoin (σ.part g) (σ.slots.erase .env) R ∧ Join g R z ∧
      ∀ m ∈ H, ∃ c, R.2.2.1.val m = some c ∧ c.held = false :=
  proof_fog_rest_share hz hsh hfree

end

end SSA.V76b54c82.SC.Pool
