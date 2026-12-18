module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Dark

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Dark
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem i3d_none {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∉ m.dom) : m.val a = none :=
  proof_i3d_none h

theorem i3d_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1)
    {m : 𝔸} (hne : l'.2.1.lk.val m ≠ l.2.1.lk.val m) :
    l.2.1.lk.val m = (θ • r.2.1).lk.val m ∧ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m :=
  proof_i3d_lk hat hat' hst hne

theorem i3d_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1)
    {m : 𝔸} (hne : l'.2.1.th.val m ≠ l.2.1.th.val m) :
    l.2.1.th.val m = (θ • r.2.1).th.val m ∧ l'.2.1.th.val m = (θ' • r'.2.1).th.val m :=
  proof_i3d_th hat hat' hst hne

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem i3d_lock_part (π : FinPerm 𝔸) (le : LockE (Part 𝔸 W Fml)) :
    (π • le).part = π • le.part :=
  proof_i3d_lock_part π le

theorem i3d_thr_part (π : FinPerm 𝔸) (te : ThrE (Part 𝔸 W Fml)) :
    (π • te).part = π • te.part :=
  proof_i3d_thr_part π te

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem i3d_tbl {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') :
    (O'.θ • O.r.2.1).toTbl = (O.θ • O.r.2.1).toTbl :=
  proof_i3d_tbl hs

theorem i3StDarkOk : I3StDarkOk M sem E own G F c τ Jr :=
  proof_i3StDarkOk

end

end SSA.V7f394f5c.SC.Pool
