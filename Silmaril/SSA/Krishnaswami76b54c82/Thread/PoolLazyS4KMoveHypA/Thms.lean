module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4K.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHypA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHypA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Vcf4d4394.SC.Pool (slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem mh_tkn_cell {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : ℓ ∈ tkn p :=
  proof_mh_tkn_cell h

theorem mh_tkn_hdl {p p₀ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (h : Join p₀ (hdl W a Q) p) : a ∈ tkn p :=
  proof_mh_tkn_hdl h

theorem mh_isHeld_smul (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld :=
  proof_mh_isHeld_smul π e

theorem mh_tact_lk_cases {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') (n : 𝔸) :
    T'.lk.val n = T.lk.val n ∨ T.lk.val n = none ∨ (∃ R, T.lk.val n = some (R, .held)) ∨
      (∃ r, l = .acquire n r) ∨ (∃ r, l = .destroy n r) :=
  proof_mh_tact_lk_cases h n

theorem mh_eact_lk_cases {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (n : 𝔸) :
    T'.lk.val n = T.lk.val n ∨ T.lk.val n = none ∨ (∃ R, T.lk.val n = some (R, .held)) ∨
      (∃ r, l = .acquire n r) ∨ (∃ r, l = .destroy n r) :=
  proof_mh_eact_lk_cases h n

theorem mh_eact_acquire {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.acquire n r) T' g') :
    n ∈ tkn g ∧ ∃ R, T.lk.val n = some (R, .free r) :=
  proof_mh_eact_acquire h

theorem mh_eact_destroy {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.destroy n r) T' g') :
    n ∈ tkn g ∧ ∃ R, T.lk.val n = some (R, .free r) :=
  proof_mh_eact_destroy h

theorem mh_eact_join {T T' : Tbl 𝔸 W Fml} {g g' pq : Part 𝔸 W Fml} {a : 𝔸}
    (h : EAct sem T g (.join a pq) T' g') :
    a ∈ tkn g ∧ ∃ Q, T.th.val a = some (Q, .stopped pq) :=
  proof_mh_eact_join h

theorem mh_move_cases {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') :
    (l = .quiet ∧ σ' = σ) ∨
      (∃ (lab : SSA.Pool.Lbl 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), l = .node lab ∧ σ' = σ.withTbl T' ∧
        EAct sem σ.toTbl g lab T' g') ∨
      (∃ (s : 𝔸) (z : X) (p : Part 𝔸 W Fml) (o : Option Fml), l = .cont s z p o) :=
  proof_mh_move_cases h

theorem mh_bsEnv_node {E : SSA.Pool.Env 𝔸 W Fml X} {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q}
    {B N : Finset 𝔸} {lab : SSA.Pool.Lbl 𝔸 W Fml} {acc : Bool}
    (h : BsEnv sem E x B N (.node lab) acc x') :
    ∃ T T' : Tbl 𝔸 W Fml, EAct sem T (E.part x.2.2) lab T' (E.part x'.2.2) :=
  proof_mh_bsEnv_node h

theorem mh_bstep_stop {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s a : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : BStep M sem σ₂ s B N (.node (.stop a p)) σ₂') :
    ∃ κ, σ₂.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) :=
  proof_mh_bstep_stop h

theorem mh_rsThr_stop {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {a : 𝔸}
    {p : Part 𝔸 W Fml} (h : RsThr M sem E d x B N (.node (.stop a p)) x') :
    ∃ κ, x.1.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) :=
  proof_mh_rsThr_stop h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem mh_roundPool_part {σa : Cfg 𝔸 S W Fml Zr} {σb : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σa σb) (g g' : Part 𝔸 W Fml) (i : Slot 𝔸) (hi : slotOwn i = true)
    (hne : i ≠ Slot.env) : σa.part g i = σb.part g' i :=
  proof_mh_roundPool_part h g g' i hi hne

theorem mh_slotOwn_smul (π : FinPerm 𝔸) (i : Slot 𝔸) : slotOwn (π • i) = slotOwn i :=
  proof_mh_slotOwn_smul π i

theorem mh_ownProd (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    ∃ g₀, BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀ :=
  proof_mh_ownProd hat

theorem mh_noExp_lib (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x)
    {ℓ : 𝔸} (hℓ : ℓ ∈ x.pool.lk.dom \ x.priv)
    (hfree : ∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) :
    bdPerm pre ℓ ∉ tkn ((Env.liberal M sem E F).part x.env) :=
  proof_mh_noExp_lib hat hne hℓ hfree

theorem mh_real_free (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : x.pool.lk.val ℓ = some e)
    (hfe : e.2.isHeld = false) :
    ∃ e' : Fml × LockE (Part 𝔸 W Fml),
      r.2.1.lk.val (θ⁻¹ (bdPerm pre ℓ)) = some e' ∧ e'.2.isHeld = false :=
  proof_mh_real_free hat he hfe

theorem mh_priv_fix (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ x.priv) : bdPerm pre a = a :=
  proof_mh_priv_fix hat ha

theorem mh_lib_tkn (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (h : n ∈ tkn ((Env.liberal M sem E F).part r.2.2.2.2)) :
    θ n ∈ tkn ((Env.liberal M sem E F).part x.env) :=
  proof_mh_lib_tkn hat h

end

end SSA.V76b54c82.SC.Pool
