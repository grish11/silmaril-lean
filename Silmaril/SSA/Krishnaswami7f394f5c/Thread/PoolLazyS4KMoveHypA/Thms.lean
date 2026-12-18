module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHypA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHypA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHypA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem mh_tkn_cell {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) : ℓ ∈ p.2.2.1.dom :=
  proof_mh_tkn_cell h

theorem mh_eact_acquire {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.acquire n r) T' g') :
    n ∈ g.2.2.1.dom ∧ ∃ R, T.lk.val n = some (R, .free r) :=
  proof_mh_eact_acquire h

theorem mh_eact_destroy {T T' : Tbl 𝔸 W Fml} {g g' r : Part 𝔸 W Fml} {n : 𝔸}
    (h : EAct sem T g (.destroy n r) T' g') :
    n ∈ g.2.2.1.dom ∧ ∃ R, T.lk.val n = some (R, .free r) :=
  proof_mh_eact_destroy h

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

theorem mh_ownProd (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    ∃ g₀, BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀ :=
  proof_mh_ownProd hat

theorem mh_noExp_lib (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x)
    {ℓ : 𝔸} (hℓ : ℓ ∈ x.pool.lk.dom \ x.priv)
    (hfree : ∀ e, x.pool.lk.val ℓ = some e → e.2.isHeld = false) :
    bdPerm pre ℓ ∉ ((Env.liberal M sem E F).part x.env).2.2.1.dom :=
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

theorem mh_lib_cell (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {n : 𝔸}
    (h : n ∈ ((Env.liberal M sem E F).part r.2.2.2.2).2.2.1.dom) :
    θ n ∈ ((Env.liberal M sem E F).part x.env).2.2.1.dom :=
  proof_mh_lib_cell hat h

end

end SSA.V7f394f5c.SC.Pool
