module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOk.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPath.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPath

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackPath
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzPub LzSt SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh bkSys)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInvAt Env.lazyOf LzThr ShownAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem sys_step_env {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (sys M sem L).step v v') : v'.2.2 = v.2.2 :=
  proof_sys_step_env h

theorem sys_sreach_env {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (sys M sem L).SReach v v') : v'.2.2 = v.2.2 :=
  proof_sys_sreach_env h

theorem bkStep_of_step {L : SSA.Pool.Env 𝔸 W Fml Z} (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q)
    (gh : BkGh 𝔸) (h : (sys M sem L).step v s') : ∃ gh', (bkSys M sem L).step (v, gh) (s', gh') :=
  proof_bkStep_of_step v s' gh h

theorem bk_tr_sys {L : SSA.Pool.Env 𝔸 W Fml Z} {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸}
    (h : (bkSys M sem L).tr v v') : (sys M sem L).tr v.1 v'.1 :=
  proof_bk_tr_sys h

theorem bk_seq_next {T : Type*} {P : T → Prop} {R : T → T → Prop} {t₀ : T} (h0 : P t₀)
    (h : ∀ t, P t → ∃ t', P t' ∧ R t t') :
    ∃ g : ℕ → T, g 0 = t₀ ∧ ∀ i, P (g i) ∧ R (g i) (g (i + 1)) :=
  proof_bk_seq_next h0 h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem shownAt_of_sys_move
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move v acc v') :
    ShownAt M sem E G Rs F v.2.2 :=
  proof_shownAt_of_sys_move h

theorem shownAt_of_reach
    {a v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach a v)
    (hv : ShownAt M sem E G Rs F v.2.2) : ShownAt M sem E G Rs F a.2.2 :=
  proof_shownAt_of_reach h hv

theorem backInv_reach (H : BackHyp M sem E own G)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    ShownAt M sem E G Rs F v.2.2 →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    ∃ gh : BkGh 𝔸, BackInvAt M sem E own G Rs F (v, gh) :=
  proof_backInv_reach H hR

theorem back_path_gh (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    ShownAt M sem E G Rs F v.2.2 →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    PrAt bs (lzOf v.2.2) →
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs gh₀ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' ∧
          BackInvAt M sem E own G Rs F (v, gh) :=
  proof_back_path_gh H hdz hR

theorem back_seq_reach (hS : BackStepOk M sem E dz own G Rs F bs)
    (hM : BackMoveOk M sem E dz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    ∀ i, ∃ t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') t ∧
      LzBackT M sem E F dz bs (f i).2 (f i).1.1 (f i).1.2.1
        ((Env.lazyOf M sem E G Rs F).part (f i).1.2.2) (lzOf (f i).1.2.2) t.1 t.2.1 t.2.2 :=
  proof_back_seq_reach hS hM htr hout hsafe hpr hK hsh hInv h0

theorem back_live_from (hS : BackStepOk M sem E dz own G Rs F bs)
    (hM : BackMoveOk M sem E dz own G Rs F bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1))) (j : ℕ)
    (hlv : ∀ i, ∃ k, i ≤ k ∧ ((bkSys M sem (Env.lazyOf M sem E G Rs F)).step (f k) (f (k + 1)) ∨
      (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f k) true (f (k + 1))))
    (hF : ∀ i, j ≤ i → F (lzOf (f i).1.2.2).env.env)
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    (hK : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2)
    (hsh : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2)
    (hInv : ∀ i, BackInvAt M sem E own G Rs F (f i))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    ∃ t : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q,
      (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') t ∧ F t.2.2.env ∧
      (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf t :=
  proof_back_live_from hS hM htr j hlv hF hout hsafe hpr hK hsh hInv h0

theorem back_steps_live (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {f : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hst : ∀ i, (sys M sem (Env.lazyOf M sem E G Rs F)).step (f i) (f (i + 1)))
    (hinl : ∃ y, (f 0).2.2 = Sum.inl y) (hF : F (lzOf (f 0).2.2).env.env)
    (hout : ∀ i, (f i).2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).2.1)
    (hK : Known (Env.lazyOf M sem E G Rs F) (f 0).1 (f 0).2.1 (f 0).2.2) {gh : BkGh 𝔸}
    (hI : BackInvAt M sem E own G Rs F (f 0, gh)) (hpr : PrAt bs (lzOf (f 0).2.2))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBackT M sem E F dz bs gh (f 0).1 (f 0).2.1
      ((Env.lazyOf M sem E G Rs F).part (f 0).2.2) (lzOf (f 0).2.2) D' σ' x') :
    (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf (D', σ', x') :=
  proof_back_steps_live H hdz hst hinl hF hout hsafe hK hI hpr h0

theorem BackInvAt.lzFG {v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (hI : BackInvAt M sem E own G Rs F v) (hF : F (lzOf v.1.2.2).env.env) :
    LzFG F G (lzOf v.1.2.2) :=
  BackInvAt.proof_lzFG hI hF

theorem bk_lib_move_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : (Env.liberal M sem E F).move o B N l acc o') (hF : F o.env) : o'.env = o.env :=
  proof_bk_lib_move_env hstuck h hF

theorem bk_bsEnv_env {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {P : E₁.Q → Bool → E₁.Q → Prop}
    (hP : ∀ q B N l acc q', E₁.move q B N l acc q' → P q acc q')
    {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E₁ a B N l acc a') : P a.2.2 acc a'.2.2 :=
  proof_bk_bsEnv_env hP h

theorem bk_lzThr_env {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G' : Finset 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E₁ G' Rs x B N l x') : x'.env = x.env :=
  proof_bk_lzThr_env h

theorem bk_lzPub_env {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E₁ x l x') :
    x'.env = x.env :=
  proof_bk_lzPub_env h

theorem bk_rest_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool}
    (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs (fun x => F x.env)).move
      x B N l acc x')
    (hF : F x.env.env) : x'.env.env = x.env.env :=
  proof_bk_rest_env hstuck h hF

theorem bk_rest_marked (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs (fun x => F x.env)).move
      x B N l true x') : F x'.env.env :=
  proof_bk_rest_marked hmk hstuck h

theorem bk_lzBd_fg (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) (hI : LzFG F G x) : LzFG F G y :=
  proof_bk_lzBd_fg hFeq h hI

theorem bk_sys_tr_F (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).tr w w') (hI : LzFG F G (lzOf w.2.2)) :
    F (lzOf w'.2.2).env.env :=
  proof_bk_sys_tr_F hFeq hstuck h hI

theorem bk_sys_marked_F (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move w true w') :
    F (lzOf w'.2.2).env.env :=
  proof_bk_sys_marked_F hmk hstuck h

end

end SSA.V76b54c82.SC.Pool
