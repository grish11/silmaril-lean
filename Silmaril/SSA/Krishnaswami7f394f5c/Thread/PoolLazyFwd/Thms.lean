module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwd
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt LzSt.start bdPerm)
open _root_.SSA.V35c1ddb8.SC.Pool (Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (PreLink)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem CpReason.free {lk : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P D : Finset 𝔸} {ℓ : 𝔸}
    (h : CpReason lk P D ℓ) :
    ∃ (R : Fml) (p : Part 𝔸 W Fml), lk.val ℓ = some (R, .free p) ∧ ℓ ∉ P :=
  CpReason.proof_free h

theorem CpReason.mono {lk lk' : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P P' D D' : Finset 𝔸}
    {ℓ : 𝔸} (h : CpReason lk P D ℓ)
    (hfr : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val a = some (R, .free p) → a ∉ P →
      ∃ R' : Fml, lk'.val a = some (R', .free p) ∧ a ∉ P')
    (hD : D ⊆ D') : CpReason lk' P' D' ℓ :=
  CpReason.proof_mono h hfr hD

theorem cpDirty_frame {lk lk' : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P P' D D' : Finset 𝔸}
    (h : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val ℓ = some (R, .free p) → ℓ ∉ P →
      CpReason lk P D ℓ)
    (hfr : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk.val a = some (R, .free p) → a ∉ P →
      ∃ R' : Fml, lk'.val a = some (R', .free p) ∧ a ∉ P')
    (hbk : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk'.val a = some (R, .free p) → a ∉ P' →
      ∃ R' : Fml, lk.val a = some (R', .free p) ∧ a ∉ P)
    (hD : D ⊆ D') :
    ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), lk'.val ℓ = some (R, .free p) → ℓ ∉ P' →
      CpReason lk' P' D' ℓ :=
  proof_cpDirty_frame h hfr hbk hD

theorem LzStepTo.mono {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V V' sn sn' : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : LzStepTo M sem E G Rs F T V sn a b) (hV : V' ⊆ V) (hsn : sn ⊆ sn') :
    LzStepTo M sem E G Rs F T V' sn' a b :=
  LzStepTo.proof_mono h hV hsn

theorem FMap.smul_val_sub {β : Type u} [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) {m m' : FMap 𝔸 β}
    (h : ∀ a b, m'.val a = some b → m.val a = some b) :
    ∀ a b, (π • m').val a = some b → (π • m).val a = some b :=
  FMap.proof_smul_val_sub π h

theorem tact_lk_held {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} {R R' : Fml}
    (h1 : T.lk.val m = some (R, .held)) (h2 : T'.lk.val m = some (R', .held)) :
    T'.lk.val m = T.lk.val m :=
  proof_tact_lk_held h h1 h2

theorem tact_th_run {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} {Q Q' : Fml}
    (h1 : T.th.val m = some (Q, .running)) (h2 : T'.th.val m = some (Q', .running)) :
    T'.th.val m = T.th.val m :=
  proof_tact_th_run h h1 h2

theorem move_held_run {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g') :
    (∀ m (R R' : Fml), σ.lk.val m = some (R, .held) → σ'.lk.val m = some (R', .held) →
      σ'.lk.val m = σ.lk.val m) ∧
    ∀ m (Q Q' : Fml), σ.th.val m = some (Q, .running) → σ'.th.val m = some (Q', .running) →
      σ'.th.val m = σ.th.val m :=
  proof_move_held_run h

theorem own_fix {Q : Type u} [MulAction (FinPerm 𝔸) Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml} {pre : List (𝔸 × 𝔸)}
    (hI : BackInv (Q := Q) sem own G gh D σ (LzSt.noFree x) gL gE) (hP : Proph pre x) {m : 𝔸}
    (hm : m ∈ x.pool.lk.dom ∪ x.pool.th.dom) : bdPerm pre m = m :=
  proof_own_fix hI hP hm

theorem lands_frame {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {Dl Dl' : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {lz : MvLbl 𝔸 W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x))
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x' r' (Dl', σl', Sum.inl x'))
    (hMv : Move sem σl g lz σl' g')
    (hlk : x'.pool.lk = x.pool.lk) (hth : x'.pool.th = x.pool.th) (hpv : x'.priv = x.priv)
    (hpk : x'.park = x.park) :
    (∀ m, σl'.lk.val m ≠ σl.lk.val m → σl'.lk.val m = (θ' • r'.2.1).toTbl.lk.val m) ∧
    ∀ m, σl'.th.val m ≠ σl.th.val m → σl'.th.val m = (θ' • r'.2.1).toTbl.th.val m :=
  proof_lands_frame hat hat' hMv hlk hth hpv hpk

theorem LzStepTo.mk' {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {lz : MvLbl 𝔸 W Fml Z}
    (hM : Move sem a.2.1 ((Env.lazyOf M sem E G Rs F).part a.2.2) lz b.2.1
      ((Env.lazyOf M sem E G Rs F).part b.2.2))
    (hs : lz.names ⊆ sn) (hd : Disjoint lz.names V)
    (hl : (∀ m, b.2.1.lk.val m ≠ a.2.1.lk.val m → b.2.1.lk.val m = T.lk.val m) ∧
      ∀ m, b.2.1.th.val m ≠ a.2.1.th.val m → b.2.1.th.val m = T.th.val m) :
    LzStepTo M sem E G Rs F T V sn a b :=
  LzStepTo.proof_mk' hM hs hd hl

theorem LzStepTo.quiet {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h2 : b.2.1 = a.2.1)
    (hp : ((Env.lazyOf M sem E G Rs F).part b.2.2).2 = ((Env.lazyOf M sem E G Rs F).part a.2.2).2) :
    LzStepTo M sem E G Rs F T V sn a b :=
  LzStepTo.proof_quiet h2 hp

theorem LzStepTo.of_tbl {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {lz : MvLbl 𝔸 W Fml Z}
    (hM : Move sem a.2.1 ((Env.lazyOf M sem E G Rs F).part a.2.2) lz b.2.1
      ((Env.lazyOf M sem E G Rs F).part b.2.2))
    (hs : lz.names ⊆ sn) (hd : Disjoint lz.names V) (hT : b.2.1.toTbl = a.2.1.toTbl) :
    LzStepTo M sem E G Rs F T V sn a b :=
  LzStepTo.proof_of_tbl hM hs hd hT

theorem start_own_lk {Q : Type u} (π : FinPerm 𝔸) (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸)
    (m : 𝔸) : (π • (LzSt.start S Y g q sn).pool).lk.val m = none ∧
      (π • (LzSt.start S Y g q sn).pool).th.val m = none :=
  proof_start_own_lk π g q sn m

theorem MvRec.of_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek : Prop}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl) (hpv : x.priv ⊆ x'.priv)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom ∨ θ' a ∈ x'.priv ∨
      ∃ (z : Zr) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont a z p o)
    (hlk : ∀ m e, (bdPerm pre' • x'.pool).lk.val m = some e →
      (bdPerm pre • x.pool).lk.val m = some e)
    (hth : ∀ m e, (bdPerm pre' • x'.pool).th.val m = some e →
      (bdPerm pre • x.pool).th.val m = some e) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek :=
  MvRec.proof_of_own hlink hpv hthr hlk hth

theorem MvRec.start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {g g' : Part 𝔸 W Fml} {o o' : LibSt 𝔸 S W Fml Y E.Q} {sn sn' : Finset 𝔸} {start : Prop}
    {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek : Prop}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom) :
    MvRec M sem E F d θ pre (LzSt.start S Y g o sn) θ' pre' (LzSt.start S Y g' o' sn') start D Dl
      q q' B N lb acc ek :=
  MvRec.proof_start hlink hthr

theorem MvRec.ofThr {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (hlink : PreLink θ pre pre' start (D ∩ lb.names) Dl) (hpv : x.priv ⊆ x'.priv)
    (hthr : ∀ a ∈ q'.1.pool.dom, a ∈ q.1.pool.dom ∨ θ' a ∈ x'.priv) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc False :=
  MvRec.proof_ofThr hlink hpv hthr

theorem MvRec.mono_ek {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} (hek : ek' → ek)
    (h : MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek) :
    MvRec M sem E F d θ pre x θ' pre' x' start D Dl q q' B N lb acc ek' :=
  MvRec.proof_mono_ek hek h

theorem FwdMoveTo.mono_ek {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D : Finset 𝔸}
    {q : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} (hek : ek' → ek)
    (h : FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek' r' l :=
  FwdMoveTo.proof_mono_ek hek h

theorem FwdMoveToW.mono_ek {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {D : Finset 𝔸}
    {q : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    {ek ek' : Prop} {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} (hek : ek' → ek)
    (h : FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l) :
    FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek' r' l :=
  FwdMoveToW.proof_mono_ek hek h

theorem thr_of_back {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml Zr} {q : (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    {σl' : Cfg 𝔸 S W Fml Z} {ρ' : Cfg 𝔸 S W Fml Y}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, q) l)
    (hrest : BackPool (bdPerm pre') σl' x' (θ' • ρ'))
    (hag : ∀ a ∈ D, θ' a = θ a)
    (hsub : (bdPerm pre' • x'.pool).pool.dom ⊆ (bdPerm pre • x.pool).pool.dom) :
    ∀ a ∈ ρ'.pool.dom, a ∈ q.1.pool.dom :=
  proof_thr_of_back hat hrest hag hsub

theorem fwdMoveOk_of {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
 {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hE : FwdMoveEnvOk M sem E own G Rs F τz d Jr)
    (hT : FwdMoveThrOk M sem E own G Rs F τz d Jr)
    (hC : FwdMoveContOk M sem E own G Rs F τz d Jr) :
    FwdMoveOk M sem E own G Rs F τz d Jr :=
  proof_fwdMoveOk_of hE hT hC

end

theorem PreLink.mono_dr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {θ : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dr' Dl : Finset 𝔸} (hr : Dr ⊆ Dr') (h : PreLink θ pre pre' start Dr Dl) :
    PreLink θ pre pre' start Dr' Dl :=
  PreLink.proof_mono_dr hr h

end SSA.V7f394f5c.SC.Pool
