module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFirst.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageRounds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdRun
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzPub LzSt SafeActs lzOf)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)

theorem sfwKeep_reach {St : Type*} {U : Sys St} {ok : St → St → Prop} {u₀ v w : St}
    (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (hv : U.Reach u₀ v) (h : U.Reach v w) :
    (sfwKeep U ok).Reach v w :=
  proof_sfwKeep_reach hok hv h

theorem sfwKeep_inf {St : Type*} {U : Sys St} {ok : St → St → Prop} {u₀ : St}
    (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (h : U.Inf u₀) :
    (sfwKeep U ok).Inf u₀ :=
  proof_sfwKeep_inf hok h

theorem sfwKeep_fut {St : Type*} {U : Sys St} {ok : St → St → Prop} {FQ BQ : St → Prop}
    {u₀ : St} (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (h : (Sys.Fut U) FQ BQ u₀) :
    (Sys.Fut (sfwKeep U ok)) FQ BQ u₀ :=
  proof_sfwKeep_fut hok h

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_step (ok : E₀.Q → Prop) (b : Bool)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).step u u') :
    (sys M sem (E₀.gate ok)).step (u.1, u.2.1, (u.2.2, b)) (u'.1, u'.2.1, (u'.2.2, b)) :=
  proof_sfw_gate_step ok b h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_move_proj {ok : E₀.Q → Prop} {acc : Bool}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move w acc w') :
    (sys M sem E₀).move (w.1, w.2.1, w.2.2.1) acc (w'.1, w'.2.1, w'.2.2.1) :=
  proof_sfw_gate_move_proj h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_move_true (ok : E₀.Q → Prop) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u') :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, true)) acc
      (u'.1, u'.2.1, (u'.2.2, true)) :=
  proof_sfw_gate_move_true ok h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_move_keep (ok : E₀.Q → Prop) (f : Bool) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u')
    (hk : KeepsInr u.2.1 u'.2.1) :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, f)) acc
      (u'.1, u'.2.1, (u'.2.2, f || acc)) :=
  proof_sfw_gate_move_keep ok f h hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_keep_or {ok : E₀.Q → Prop} {acc : Bool}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move w acc w') (hf : w.2.2.2 = false) :
    KeepsInr w.2.1 w'.2.1 ∨ ok w.2.2.1 :=
  proof_sfw_gate_keep_or h hf

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_move_ok (ok : E₀.Q → Prop) (f : Bool) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u')
    (hok : ok u.2.2) :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, f)) acc
      (u'.1, u'.2.1, (u'.2.2, f || acc)) :=
  proof_sfw_gate_move_ok ok f h hok

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_chain_keep (ok : E₀.Q → Prop) (f : Bool)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q}
    (h : Relation.ReflTransGen
      (fun a b => (sys M sem E₀).move a false b ∧ KeepsInr a.2.1 b.2.1) u u') :
    Relation.ReflTransGen (fun a b => (sys M sem (E₀.gate ok)).move a false b)
      (u.1, u.2.1, (u.2.2, f)) (u'.1, u'.2.1, (u'.2.2, f)) :=
  proof_sfw_gate_chain_keep ok f h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem sfw_gate_chain_true (ok : E₀.Q → Prop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E₀).move a false b) u u') :
    Relation.ReflTransGen (fun a b => (sys M sem (E₀.gate ok)).move a false b)
      (u.1, u.2.1, (u.2.2, true)) (u'.1, u'.2.1, (u'.2.2, true)) :=
  proof_sfw_gate_chain_true ok h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {F : E.Q → Prop}

theorem lib_move_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : (Env.liberal M sem E F).move o B N l acc o') (hF : F o.env) : o'.env = o.env :=
  proof_lib_move_env hstuck h hF

theorem bsEnv_env {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {P : E₁.Q → E₁.Q → Prop}
    (hP : ∀ q B N l acc q', E₁.move q B N l acc q' → P q q')
    {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E₁ a B N l acc a') : P a.2.2 a'.2.2 :=
  proof_bsEnv_env hP h

theorem lzThr_keep {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G' : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E₁ G' Rs x B N l x') :
    x'.env = x.env ∧ x'.wait ⊆ x.wait ∪ B ∧ x.seen ⊆ x'.seen :=
  proof_lzThr_keep h

theorem lzPub_keep {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E₁ x l x') :
    x'.env = x.env ∧ x'.wait = x.wait ∧ x.seen ⊆ x'.seen :=
  proof_lzPub_keep h

theorem rest_move_inv (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {hid : LibSt 𝔸 S W Fml Y E.Q → Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F' : LibSt 𝔸 S W Fml Y E.Q → Prop}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool} (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G hid Rs F').move x B N l acc x')
    (hB : Disjoint B G) (hI : LzInv F G x) : LzInv F G x' :=
  proof_rest_move_inv hstuck h hB hI

theorem lzBd_inv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) (hI : LzInv F G x) : LzInv F G y :=
  proof_lzBd_inv hFeq h hI

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {F : E.Q → Prop}

variable {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

theorem lz_move_inv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move w acc w') (hG : G ⊆ w.1)
    (hI : LzInv F G (lzOf w.2.2)) : G ⊆ w'.1 ∧ LzInv F G (lzOf w'.2.2) :=
  proof_lz_move_inv hFeq hstuck h hG hI

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E : SSA.Pool.Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
  {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem cfg_atBot_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X}
    (h : σ.AtBot) : (π • σ).AtBot :=
  proof_cfg_atBot_smul π h

theorem FwdAtW.atBot (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hb : r.2.1.AtBot) :
    l.2.1.AtBot :=
  FwdAtW.proof_atBot hw hb

theorem FwdAtW.lzFQ (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) (b : Bool) :
    lzFQ F (l.1, l.2.1, (l.2.2, b)) :=
  FwdAtW.proof_lzFQ hFeq hw hF b

theorem FwdAtW.lzBQ (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hb : r.2.2.1.AtBot ∨ r.2.2.2.2.pool.AtBot) (b : Bool) : lzBQ (l.1, l.2.1, (l.2.2, b)) :=
  FwdAtW.proof_lzBQ hw hb b

theorem FwdAtW.lzInv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) :
    G ⊆ l.1 ∧ LzInv F G (lzOf l.2.2) :=
  FwdAtW.proof_lzInv hFeq hw hF

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

theorem lz_chain_gate (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') (f : Bool)
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q}
    (h : Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) w w')
    (hG : G ⊆ w.1) (hI : LzInv F G (lzOf w.2.2)) :
    Relation.ReflTransGen
        (fun a b => (sys M sem ((Env.lazyOf M sem E G Rs F).gate
          fun q => F (lzOf q).env.env)).move a false b)
        (w.1, w.2.1, (w.2.2, f)) (w'.1, w'.2.1, (w'.2.2, f)) ∧
      G ⊆ w'.1 ∧ LzInv F G (lzOf w'.2.2) :=
  proof_lz_chain_gate hFeq hstuck f h hG hI

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

variable {τ : A → X} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

/-- Transport the marked future to the lazy observer under the transition,
continuation, marking and safety hypotheses. -/
theorem fwd_lazy_fut
    {R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q → Prop}
    (hat : ∀ θ pre gh x r l, R θ pre gh x r l →
      FwdAt M sem E own G Rs F (Sum.map id τ) d θ pre gh x r l)
    (hstep : ∀ θ pre gh x r r' l, R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).step r r' → SafeActs M l.2.1 →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre gh' x r' l')
    (hmove : ∀ θ pre gh x r r' l (acc : Bool), R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).move r acc r' →
      (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
      r'.2.2.1.out = FMap.empty →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) →
      (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
        (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre' gh' x' r' l')
    (hcont : FwdContInlOk M sem τ d)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {l₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q}
    (hsafe : ∀ l, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach l₀ l → SafeActs M l.2.1)
    {P : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Env.goOn M sem E F d).gate fun x => F x.2.2.env).Q → Prop}
    {θ₀ : FinPerm 𝔸} {pre₀ : List (𝔸 × 𝔸)} {gh₀ : BkGh 𝔸}
    {x₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q}
    (h0 : R θ₀ pre₀ gh₀ x₀ r₀ l₀)
    (hfut : (Sys.Fut (sfwKeep ((sys M sem ((Env.goOn M sem E F d).gate fun x => F x.2.2.env)).into P)
      fun v v' => RealTrOk Jr (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1))) (goFQ F) goBQ
        (r₀.1, r₀.2.1, (r₀.2.2, false))) :
    (Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env))) (lzFQ F) lzBQ
      (l₀.1, l₀.2.1, (l₀.2.2, false)) :=
  proof_fwd_lazy_fut hat hstep hmove hcont hFeq hstuck hsafe h0 hfut

end

end SSA.V76b54c82.SC.Pool
