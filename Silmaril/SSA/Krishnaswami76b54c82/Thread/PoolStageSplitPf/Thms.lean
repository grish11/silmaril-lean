module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageSplitPf.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageSplitPf

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageSplitPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Sys3

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys3

section

variable {St : Type*}

theorem inf_apart_of_joined {W : Sys3 St} {F : St → Prop} {s : St} (h : W.joined.Inf s) :
    (W.apart F).Inf s :=
  proof_inf_apart_of_joined h

end

end SSA.V76b54c82.Sys3

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

theorem gone3_of {t : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (ht : t ∈ v.1) (hn : ¬ Stay3 t v) : Gone3 t v :=
  proof_gone3_of ht hn

theorem Gone3.not_stay {t : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) : ¬ Stay3 t v :=
  Gone3.proof_not_stay h

theorem BStep.pool_none {X : Type u} [Nominal 𝔸 X] {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s t : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂')
    (ht : σ₂.pool.val t = none) (htB : t ∉ B) : σ₂'.pool.val t = none :=
  BStep.proof_pool_none h ht htB

theorem gone3_a {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (ha : (W3r M sem E d).a v v') : Gone3 t v' :=
  proof_gone3_a h ha

theorem gone3_b {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (hb : (W3r M sem E d).b v v') : Gone3 t v' :=
  proof_gone3_b h hb

theorem gone3_m {t : 𝔸} {acc : Bool}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (hm : (W3r M sem E d).m v acc v') : Gone3 t v' :=
  proof_gone3_m h hm

theorem gone3_tr {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (ht : (W3r M sem E d).joined.tr v v') : Gone3 t v' :=
  proof_gone3_tr h ht

theorem w3r_names {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (ht : (W3r M sem E d).joined.tr v v') : v.1 ⊆ v'.1 :=
  proof_w3r_names ht

theorem joined_sreach_into {t : 𝔸}
    {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.SReach v w) (ht : t ∈ v.1) (hw : Stay3 t w) :
    Stay3 t v ∧ (SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).joined.SReach v w :=
  proof_joined_sreach_into h ht hw

theorem joined_reach_stay {t : 𝔸}
    {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.Reach v w) (ht : t ∈ v.1) (hw : Stay3 t w) : Stay3 t v :=
  proof_joined_reach_stay h ht hw

theorem frel_stay {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) (ht : t ∈ u.2.1.pool.dom) : Stay3 t v :=
  proof_frel_stay h ht

theorem frel_mem {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) (hs : Stay3 t v) : t ∈ v.1 :=
  proof_frel_mem h hs

theorem split_into_wsim (hW : NomSepAlg.W1 𝔸 W) (t : 𝔸) :
    Sys.WSim ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom)
      (SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).joined
      (fun u v => FRelOf sem E (Sound M sem E) d u v ∧ t ∈ u.2.1.pool.dom) (fun _ => 0) :=
  proof_split_into_wsim hW t

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem split_gate_sim (F : E.Q → Prop)
    (hkeep : ∀ q B N l acc q', F q → E.move q B N l acc q' → F q') (t : 𝔸) :
    Sys.Sim ((SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).apart fun v => F v.2.2.2.2)
      ((sys M sem ((E.resume M sem d F).gate fun x => F x.2.2)).into (StaysG t))
      (fun v g => ∃ b, (b = true ∨ F v.2.2.2.2) ∧ g = (v.1, v.2.1, (v.2.2, b))) :=
  proof_split_gate_sim F hkeep t

theorem gate_tr_joined {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).tr g g') :
    (W3r M sem E d).joined.tr (g.1, g.2.1, g.2.2.1) (g'.1, g'.2.1, g'.2.2.1) :=
  proof_gate_tr_joined h

theorem gate_reach_joined {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach g g') :
    (W3r M sem E d).joined.Reach (g.1, g.2.1, g.2.2.1) (g'.1, g'.2.1, g'.2.2.1) :=
  proof_gate_reach_joined h

theorem gate_reach_into {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop} {t : 𝔸}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach g g') (ht : t ∈ g.1)
    (hw : StaysG t g') :
    ((sys M sem ((E.resume M sem d F).gate ok)).into (StaysG t)).Reach g g' :=
  proof_gate_reach_into h ht hw

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem lib_move_keep (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (x : LibSt 𝔸 S W Fml Y E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool)
    (x' : LibSt 𝔸 S W Fml Y E.Q) (hF : F x.env) (hm : (Env.liberal M sem E F).move x B N l acc x') :
    F x'.env :=
  proof_lib_move_keep hstuck x B N l acc x' hF hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem split_prefix (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} (hF : LFirst M sem E F G D T t p ot o)
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hr : (sys M sem (Env.liberal M sem E F)).Reach (D, Cfg.one T t (Tree.dagger c a) p ot, o) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q) (b₁ : Bool),
      (sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).Reach
        (D, Cfg.one T t (Tree.rounds c m a) p ot, ((idleRest, (Env.liberal M sem E F).part o, o), false))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u₁
        (D₁, τ₁, x₁) :=
  proof_split_prefix H hsdG hFeq hF hm ha hr

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem stageSplitFutOk : StageSplitFutOk M sem J₀ J' sd c c' τ :=
  proof_stageSplitFutOk

theorem stageSplitOk : StageSplitOk M sem J₀ J' sd c c' τ :=
  proof_stageSplitOk

end

end SSA.V76b54c82.SC.Pool
