module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqC.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqD

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] in
theorem fta2_without_val {β : Type*} (m : FMap 𝔸 β) (P : Finset 𝔸) (a : 𝔸) :
    (m.without P).val a = if a ∈ P then none else m.val a :=
  proof_fta2_without_val m P a

omit [Infinite 𝔸] in
theorem fta2_mapOn_val {β : Type*} (m : FMap 𝔸 β) (H : Finset 𝔸) (f : β → β) (a : 𝔸) :
    (m.mapOn H f).val a = if a ∈ H then (m.val a).map f else m.val a :=
  proof_fta2_mapOn_val m H f a

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem fta2_setHeld_setHeld (c : LCell Fml) (b b' : Bool) :
    (c.setHeld b).setHeld b' = c.setHeld b' :=
  proof_fta2_setHeld_setHeld c b b'

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem fta2_setHeld_self (c : LCell Fml) {b : Bool} (h : c.held = b) : c.setHeld b = c :=
  proof_fta2_setHeld_self c h

theorem fta2_lift {g r S : Part 𝔸 W Fml} {P H : Finset 𝔸} (hr : Disjoint (tkn r) P)
    (hH : ∀ m ∈ H, m ∉ P → ∃ c, g.2.2.1.val m = some c ∧ c.held = false)
    (h : Join (markHeld H (stripTok P g)) r S) :
    ∃ g', Join g r g' ∧ markHeld H (stripTok P g') = S :=
  proof_fta2_lift hr hH h

omit [Infinite 𝔸] in
theorem fta2_mh_insert {g : Part 𝔸 W Fml} {P H : Finset 𝔸} {n : 𝔸} (c : LCell Fml)
    (hP : n ∉ P) (hH : n ∉ H) :
    markHeld H (stripTok P ((g.1, g.2.1, g.2.2.1.insert n c, g.2.2.2) : Part 𝔸 W Fml)) =
      ((markHeld H (stripTok P g)).1, (markHeld H (stripTok P g)).2.1,
        (markHeld H (stripTok P g)).2.2.1.insert n c, (markHeld H (stripTok P g)).2.2.2) :=
  proof_fta2_mh_insert c hP hH

theorem fta2_smul_val_fix {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    (hfix : ∀ b ∈ m.dom, π b = b) (a : 𝔸) :
    (π • m).val a = (m.val a).map fun b => π • b :=
  proof_fta2_smul_val_fix hfix a

omit [Infinite 𝔸] in
theorem fta2_bd_fix_of {pre : List (𝔸 × 𝔸)} {a : 𝔸} {V : Finset 𝔸} (hw : ∀ b ∈ pre, b.1 ∈ V)
    (haV : a ∉ V) (h2 : ∀ b ∈ pre, b.2 ≠ a) : bdPerm pre a = a :=
  proof_fta2_bd_fix_of hw haV h2

end

end SSA.V76b54c82.SC.Pool
