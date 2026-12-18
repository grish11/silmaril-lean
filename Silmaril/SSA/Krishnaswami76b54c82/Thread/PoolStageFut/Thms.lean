module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageFut

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Sys

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys
open _root_.SSA.Sys (Reach)

section

variable {St : Type*} {S : Sys St} {FQ BQ P : St → Prop}

theorem Fut.of_reach {u u' : St} (hr : S.Reach u u') (h : (Sys.Fut S) FQ BQ u') : (Sys.Fut S) FQ BQ u :=
  Fut.proof_of_reach hr h

/-- At the false marking only the infinite-run case remains. -/
theorem fut_false_iff {u : St} : (Sys.Fut S) (fun _ => False) BQ u ↔ S.Inf u :=
  proof_fut_false_iff

theorem Fut.mono {FQ' BQ' : St → Prop} (hF : ∀ w, FQ w → FQ' w) (hB : ∀ w, FQ w → BQ w → BQ' w)
    {u : St} (h : (Sys.Fut S) FQ BQ u) : (Sys.Fut S) FQ' BQ' u :=
  Fut.proof_mono hF hB h

theorem Fut.of_into {u : St} (h : (Sys.Fut (S.into P)) FQ BQ u) : (Sys.Fut S) FQ BQ u :=
  Fut.proof_of_into h

theorem Reach.into_of_aux {u a w : St} (hr : S.Reach a w)
    (hP : ∀ v, S.Reach a v → S.Reach v w → v = u ∨ P v) :
    (S.into P).Reach a w ∨ (S.into P).Reach u w :=
  Reach.proof_into_of_aux hr hP

theorem Reach.into_of {u w : St} (hr : S.Reach u w)
    (hP : ∀ v, S.Reach u v → S.Reach v w → v = u ∨ P v) : (S.into P).Reach u w :=
  Reach.proof_into_of hr hP

theorem Fut.into_or (hFQ : ∀ w w', FQ w → S.step w w' → FQ w') {u : St} (h : (Sys.Fut S) FQ BQ u) :
    (∃ u₁, S.Reach u u₁ ∧ ¬ P u₁ ∧ (Sys.Fut S) FQ BQ u₁) ∨ (Sys.Fut (S.into P)) FQ BQ u :=
  Fut.proof_into_or hFQ h

end

end SSA.V76b54c82.Sys

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem ShowsLeS.fut {X : Type u} [Nominal 𝔸 X] {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShowsLeS M sem Sp s c c' p) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : s ⊆ D)
    (hK : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) (FQ BQ : E.Q → Prop)
    (hf : (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2) (D, Cfg.one T t c p o, q)) :
    (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2) (D, Cfg.one T t c' p o, q) :=
  ShowsLeS.proof_fut h hD hK hSp hF FQ BQ hf

theorem fut_of_gate {Y₁ A₁ : Type u} [Nominal 𝔸 Y₁] [Nominal 𝔸 A₁]
    {E₀ : SSA.Pool.Env 𝔸 W Fml (Y₁ ⊕ A₁)} (ok : E₀.Q → Prop)
    {FQ BQ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y₁ ⊕ A₁) × E₀.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml (Y₁ ⊕ A₁) × (E₀.gate ok).Q}
    (h : (Sys.Fut (sys M sem (E₀.gate ok))) (fun w => FQ (w.1, w.2.1, w.2.2.1))
      (fun w => BQ (w.1, w.2.1, w.2.2.1)) u) :
    (Sys.Fut (sys M sem E₀)) FQ BQ (u.1, u.2.1, u.2.2.1) :=
  proof_fut_of_gate ok h

theorem lazyGateF_false (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') :
    lazyGateF M sem E G (fun _ => False) J c τ = lazyGate M sem E G J c τ :=
  proof_lazyGateF_false E G J c τ

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}

theorem bsEnv_move {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (h : BsEnv sem E a B N l acc a') :
    ∃ B' N' l' q', E.move a.2.2 B' N' l' acc q' :=
  proof_bsEnv_move h

theorem lib_keep_F (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).tr v v') (hF : F v.2.2.env) : F v'.2.2.env :=
  proof_lib_keep_F hstuck h hF

theorem lib_move_true (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {b : Bool}
    (h : (sys M sem (Env.liberal M sem E F)).move v b v') (hF : F v.2.2.env) :
    (sys M sem (Env.liberal M sem E F)).move v true v' :=
  proof_lib_move_true hstuck h hF

theorem lib_marked_F (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).move v true v') : F v.2.2.env :=
  proof_lib_marked_F hmk h

theorem div_of_live_stuck (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hF : F u.2.2) (h : (SSA.V6807f849.Sys.live (sys M sem E)).Inf u) :
    (sys M sem E).Div u :=
  proof_div_of_live_stuck hstuck hF h

theorem lib_reach_F (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).Reach v v') (hF : F v.2.2.env) : F v'.2.2.env :=
  proof_lib_reach_F hstuck h hF

theorem libDiv_fut (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : ∃ v, (sys M sem (Env.liberal M sem E F)).Reach u v ∧ F v.2.2.env ∧ LibFut M sem E F v) :
    (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ u :=
  proof_libDiv_fut hstuck h

theorem libJoinF_fut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q') {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hf : (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ v) : DivF M sem E F u :=
  proof_libJoinF_fut hW hE hI hM hL hsem hTok hN hFeq hstuck hmk h hf

end

end SSA.V76b54c82.SC.Pool
