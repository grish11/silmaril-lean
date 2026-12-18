module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFirst.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageRounds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdRun
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzBd.one_not_seen LzPub LzSt LzSt.seen_subset SafeActs bdPerm
  lzOf)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)

theorem proof_sfwKeep_reach {St : Type*} {U : Sys St} {ok : St → St → Prop} {u₀ v w : St}
    (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (hv : U.Reach u₀ v) (h : U.Reach v w) :
    (sfwKeep U ok).Reach v w := by
  induction h with
  | refl => exact Sys.Reach.refl _
  | @tail w₁ w₂ h₁ ht ih =>
    have hok' := hok w₁ w₂ (hv.trans h₁) ht
    refine ih.trans (Relation.ReflTransGen.single ?_)
    rcases ht with hs | ⟨b, hb⟩
    · exact Or.inl ⟨hs, hok'⟩
    · exact Or.inr ⟨b, hb, hok'⟩

theorem proof_sfwKeep_inf {St : Type*} {U : Sys St} {ok : St → St → Prop} {u₀ : St}
    (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (h : U.Inf u₀) :
    (sfwKeep U ok).Inf u₀ := by
  refine ⟨fun v => U.Reach u₀ v ∧ U.Inf v, ⟨Sys.Reach.refl _, h⟩, ?_⟩
  rintro v ⟨hv, hi⟩
  obtain ⟨v₁, v₂, hr, hm, hi'⟩ := hi.unfold
  have hv₁ : U.Reach u₀ v₁ := hv.trans hr
  exact ⟨v₁, v₂, proof_sfwKeep_reach hok hv hr, ⟨hm, hok v₁ v₂ hv₁ (Or.inr ⟨true, hm⟩)⟩,
    hv₁.trans (Sys.Reach.move hm), hi'⟩

theorem proof_sfwKeep_fut {St : Type*} {U : Sys St} {ok : St → St → Prop} {FQ BQ : St → Prop}
    {u₀ : St} (hok : ∀ v v', U.Reach u₀ v → U.tr v v' → ok v v') (h : (Sys.Fut U) FQ BQ u₀) :
    (Sys.Fut (sfwKeep U ok)) FQ BQ u₀ := by
  rcases h with ⟨w, h1, h2, h3⟩ | h | ⟨w, h1, h2, h3⟩
  · refine Or.inl ⟨w, proof_sfwKeep_reach hok (Sys.Reach.refl _) h1, h2, ?_⟩
    refine ⟨fun v => U.Reach u₀ v ∧ U.Div v, ⟨h1, h3⟩, ?_⟩
    rintro v ⟨hv, hd⟩
    rcases hd.unfold with hb | ⟨v', hs, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨v', ⟨hs, hok v v' hv (Or.inl hs)⟩, hv.trans (Sys.Reach.step hs), hd'⟩
  · exact Or.inr (Or.inl (proof_sfwKeep_inf hok h))
  · exact Or.inr (Or.inr ⟨w, proof_sfwKeep_reach hok (Sys.Reach.refl _) h1, h2, h3⟩)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}

theorem proof_sfw_gate_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    (ok : E₀.Q → Prop) (b : Bool)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).step u u') :
    (sys M sem (E₀.gate ok)).step (u.1, u.2.1, (u.2.2, b)) (u'.1, u'.2.1, (u'.2.2, b)) := by
  cases h with
  | @mk D σ σ' q t B N z hF hs hd =>
    exact EStep.mk (part := (E₀.gate ok).part) (q := (q, b)) hF hs hd

theorem proof_sfw_gate_move_proj {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    {ok : E₀.Q → Prop} {acc : Bool}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move w acc w') :
    (sys M sem E₀).move (w.1, w.2.1, w.2.2.1) acc (w'.1, w'.2.1, w'.2.2.1) := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd => exact EMove.mk hF hmE.1 hmv hfit hd

theorem proof_sfw_gate_move_true {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    (ok : E₀.Q → Prop) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u') :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, true)) acc
      (u'.1, u'.2.1, (u'.2.2, true)) := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    exact EMove.mk (part := (E₀.gate ok).part) (q := (q, true)) (q' := (q', true)) hF
      ⟨hmE, rfl, fun _ _ _ _ _ => Or.inl rfl⟩ hmv hfit hd

theorem proof_sfw_gate_move_keep {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    (ok : E₀.Q → Prop) (f : Bool) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u')
    (hk : KeepsInr u.2.1 u'.2.1) :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, f)) acc
      (u'.1, u'.2.1, (u'.2.2, f || acc)) := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    refine EMove.mk (part := (E₀.gate ok).part) (q := (q, f)) (q' := (q', f || acc)) hF
      ⟨hmE, rfl, fun s a r o e => ?_⟩ hmv hfit hd
    subst e
    cases hmv with
    | cont ho _ _ =>
      have h1 := hk _ _ _ ho
      simp [Cfg.dropTok, Cfg.dropOut] at h1

theorem proof_sfw_gate_keep_or {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    {ok : E₀.Q → Prop} {acc : Bool}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move w acc w') (hf : w.2.2.2 = false) :
    KeepsInr w.2.1 w'.2.1 ∨ ok w.2.2.1 := by
  by_cases hok : ok w.2.2.1
  · exact Or.inr hok
  left
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    obtain ⟨-, -, hg⟩ := hmE
    intro s x r ho
    cases hmv with
    | quiet _ => exact ho
    | node _ _ => exact ho
    | @cont _ t y p p' hot _ _ =>
      by_cases hst : s = t
      · subst hst
        rw [hot] at ho
        cases y with
        | inl y' => cases ho
        | inr a' =>
          rcases hg s a' p _ rfl with h | h
          · exact absurd (hf.symm.trans h) (by decide)
          · exact absurd h hok
      · show (σ.out.erase t).val s = _
        rw [FMap.val_erase_of_ne _ hst]
        exact ho

theorem proof_sfw_gate_move_ok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {X : Type u} {E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    (ok : E₀.Q → Prop) (f : Bool) {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q} (h : (sys M sem E₀).move u acc u')
    (hok : ok u.2.2) :
    (sys M sem (E₀.gate ok)).move (u.1, u.2.1, (u.2.2, f)) acc
      (u'.1, u'.2.1, (u'.2.2, f || acc)) := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    exact EMove.mk (part := (E₀.gate ok).part) (q := (q, f)) (q' := (q', f || acc)) hF
      ⟨hmE, rfl, fun _ _ _ _ _ => Or.inr hok⟩ hmv hfit hd

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem proof_sfw_gate_chain_keep (ok : E₀.Q → Prop) (f : Bool)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q}
    (h : Relation.ReflTransGen
      (fun a b => (sys M sem E₀).move a false b ∧ KeepsInr a.2.1 b.2.1) u u') :
    Relation.ReflTransGen (fun a b => (sys M sem (E₀.gate ok)).move a false b)
      (u.1, u.2.1, (u.2.2, f)) (u'.1, u'.2.1, (u'.2.2, f)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    have := proof_sfw_gate_move_keep (M := M) (sem := sem) ok f hm.1 hm.2
    rw [Bool.or_false] at this
    exact ih.tail this

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 X] in
theorem proof_sfw_gate_chain_true (ok : E₀.Q → Prop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E₀.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E₀).move a false b) u u') :
    Relation.ReflTransGen (fun a b => (sys M sem (E₀.gate ok)).move a false b)
      (u.1, u.2.1, (u.2.2, true)) (u'.1, u'.2.1, (u'.2.2, true)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (proof_sfw_gate_move_true (M := M) (sem := sem) ok hm)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {F : E.Q → Prop}

theorem proof_lib_move_env (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : (Env.liberal M sem E F).move o B N l acc o') (hF : F o.env) : o'.env = o.env := by
  rcases h with ⟨h, -⟩ | ⟨h, -, -⟩
  · cases h <;> rfl
  · generalize ha : (o.pool, o.prod, o.env) = a at h
    generalize ha' : (o'.pool, o'.prod, o'.env) = a' at h
    cases h with
    | env hm _ _ _ =>
      cases ha
      exact (hstuck _ hF _ _ _ _ _ hm).elim
    | take hm _ _ _ _ =>
      cases ha
      exact (hstuck _ hF _ _ _ _ _ hm).elim

theorem proof_bsEnv_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {P : E₁.Q → E₁.Q → Prop}
    (hP : ∀ q B N l acc q', E₁.move q B N l acc q' → P q q')
    {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E₁ a B N l acc a') : P a.2.2 a'.2.2 := by
  cases h with
  | env hm _ _ _ => exact hP _ _ _ _ _ _ hm
  | take hm _ _ _ _ => exact hP _ _ _ _ _ _ hm

theorem proof_lzThr_keep {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G' : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    (h : LzThr M sem E₁ G' Rs x B N l x') :
    x'.env = x.env ∧ x'.wait ⊆ x.wait ∪ B ∧ x.seen ⊆ x'.seen := by
  cases h with
  | out =>
    exact ⟨rfl, Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_left⟩
  | own => exact ⟨rfl, Finset.subset_union_left, Finset.subset_union_left⟩
  | resume =>
    exact ⟨rfl, subset_rfl, Finset.subset_union_left.trans Finset.subset_union_left⟩

theorem proof_lzPub_keep {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {Z : Type u} [Nominal 𝔸 Z]
    {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {x x' : LzSt 𝔸 S W Fml Y E₁.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E₁ x l x') :
    x'.env = x.env ∧ x'.wait = x.wait ∧ x.seen ⊆ x'.seen := by
  cases h with
  | rel => exact ⟨rfl, rfl, Finset.subset_union_left⟩
  | stop => exact ⟨rfl, rfl, Finset.subset_union_left⟩

theorem proof_rest_move_inv (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {hid : LibSt 𝔸 S W Fml Y E.Q → Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F' : LibSt 𝔸 S W Fml Y E.Q → Prop}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool} (h : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G hid Rs F').move x B N l acc x')
    (hB : Disjoint B G) (hI : LzInv F G x) : LzInv F G x' := by
  obtain ⟨hc, -, -, -, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := hI
  rcases hc with ⟨ht, -, -⟩ | ⟨hp, -⟩ | ⟨l₀, -, hbs, -, hw, -, -, hs, -⟩
  · obtain ⟨he, hw, hs⟩ := proof_lzThr_keep ht
    refine ⟨by rw [he]; exact h1, h2.trans hs, ?_⟩
    exact Finset.disjoint_of_subset_right hw (Finset.disjoint_union_right.2 ⟨h3, hB.symm⟩)
  · obtain ⟨he, hw, hs⟩ := proof_lzPub_keep hp
    exact ⟨by rw [he]; exact h1, h2.trans hs, by rw [hw]; exact h3⟩
  · have he := proof_bsEnv_env (P := fun (o o' : LibSt 𝔸 S W Fml Y E.Q) => F o.env → o'.env = o.env)
      (fun _ _ _ _ _ _ hm hF => proof_lib_move_env hstuck hm hF) hbs
    refine ⟨?_, ?_, ?_⟩
    · have : x'.env.env = x.env.env := he h1
      rw [this]; exact h1
    · rw [hs]; exact h2.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · rw [hw]; exact h3

theorem proof_lzBd_inv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) (hI : LzInv F G x) : LzInv F G y := by
  have key : ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (w u : 𝔸), w ∈ x.wait →
      u ∉ x.seen → LzInv F G x → LzInv F G (x.bind w u) := by
    rintro x w u hw hu ⟨h1, h2, h3⟩
    have hfix : ∀ a ∈ G, FinPerm.swap w u a = a := fun a ha =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.1 h3 ha (e ▸ hw))
        (fun e => hu (e ▸ h2 ha))
    refine ⟨hFeq _ hfix _ h1, ?_, ?_⟩
    · intro a ha
      show a ∈ x.seen.map (FinPerm.swap w u).toEmbedding
      rw [Finset.mem_map]
      exact ⟨a, h2 ha, hfix a ha⟩
    · rw [Finset.disjoint_left]
      intro a ha hw'
      have h' := Finset.mem_of_mem_erase hw'
      rw [Finset.mem_map] at h'
      obtain ⟨b, hb, e⟩ := h'
      have hba : b = a := (FinPerm.swap w u).injective (e.trans (hfix a ha).symm)
      exact Finset.disjoint_left.1 h3 ha (hba ▸ hb)
  induction h with
  | one hw _ hs _ => exact key _ _ _ hw (LzBd.one_not_seen hs) hI
  | more _ hw _ hs ih => exact key _ _ _ hw (LzBd.one_not_seen hs) ih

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

theorem proof_lz_move_inv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (h : (sys M sem (Env.lazyOf M sem E G Rs F)).move w acc w') (hG : G ⊆ w.1)
    (hI : LzInv F G (lzOf w.2.2)) : G ⊆ w'.1 ∧ LzInv F G (lzOf w'.2.2) := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    refine ⟨fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ (hG ha)), ?_⟩
    have hB : Disjoint B G :=
      Finset.disjoint_of_subset_right hG (Finset.disjoint_union_right.1 hd).1
    rcases q with x | ⟨x, g⟩ <;> rcases q' with x' | ⟨x', g'⟩
    · have hm : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs
          (fun x => F x.env)).move x B N l acc x' := hmE
      exact proof_rest_move_inv hstuck hm hB hI
    · obtain ⟨y₀, hbd, hm, -⟩ := hmE
      have hm' : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem (Env.liberal M sem E F) G (fun q => q.free) Rs
          (fun x => F x.env)).move y₀ B N l acc x' := hm
      exact proof_rest_move_inv hstuck hm' hB (proof_lzBd_inv hFeq hbd hI)
    · obtain ⟨rfl, -⟩ := hmE
      exact hI
    · exact hmE.elim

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

theorem proof_cfg_atBot_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X}
    (h : σ.AtBot) : (π • σ).AtBot := by
  obtain ⟨t, p, ht⟩ := h
  refine ⟨π t, π • p, ?_⟩
  rw [Cfg.smul_pool, FMap.smul_val_of_some π ht, Prod.smul_mk, Tree.smul_bot]

theorem FwdAtW.proof_atBot (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hb : r.2.1.AtBot) :
    l.2.1.AtBot := by
  obtain ⟨t, p, ht⟩ := proof_cfg_atBot_smul θ hb
  refine ⟨t, p, ?_⟩
  rw [hw.round.pool t, ht]
  simp [Tree.bot_bind]

theorem FwdAtW.proof_lzFQ (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) (b : Bool) :
    lzFQ F (l.1, l.2.1, (l.2.2, b)) := by
  refine ⟨⟨x, hw.st⟩, ?_⟩
  show F (lzOf l.2.2).env.env
  rw [hw.st]
  show F x.env.env
  rw [hw.env]
  exact hFeq θ hw.fixG _ hF

theorem FwdAtW.proof_lzBQ (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hb : r.2.2.1.AtBot ∨ r.2.2.2.2.pool.AtBot) (b : Bool) : lzBQ (l.1, l.2.1, (l.2.2, b)) := by
  show (lzOf l.2.2).pool.AtBot ∨ (lzOf l.2.2).env.pool.AtBot
  rw [hw.st]
  rcases hb with hb | hb
  · left
    obtain ⟨t, p, ht⟩ := proof_cfg_atBot_smul θ hb
    have h2 : (bdPerm pre • x.pool).AtBot := ⟨t, p, by rw [← hw.rest.pool]; exact ht⟩
    have h3 := proof_cfg_atBot_smul (bdPerm pre)⁻¹ h2
    rwa [inv_smul_smul] at h3
  · right
    show x.env.pool.AtBot
    rw [hw.env]
    exact proof_cfg_atBot_smul θ hb

theorem FwdAtW.proof_lzInv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) :
    G ⊆ l.1 ∧ LzInv F G (lzOf l.2.2) := by
  suffices h : G ⊆ l.1 ∧ LzInv F G x by rw [hw.st]; exact h
  have hsup : Supports (↑l.1 : Set 𝔸) x := by
    have h := hw.knownL.state
    rw [hw.st] at h
    exact supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h
  have hsl : x.seen ⊆ l.1 := LzSt.seen_subset (x := x) hsup
  have hFx : F x.env.env := by
    rw [hw.env]
    exact hFeq θ hw.fixG _ hF
  rcases hw.phase with ⟨-, g, sn, hx, -, hps⟩ | ⟨-, -, hbi⟩
  · have hs : x.seen = sn := (congrArg LzSt.seen hx).trans rfl
    have hwt : x.wait = ∅ := (congrArg LzSt.wait hx).trans rfl
    have hG : G ⊆ x.seen := hs ▸ hps.seen.2.1
    exact ⟨hG.trans hsl, hFx, hG, by rw [hwt]; exact Finset.disjoint_empty_right _⟩
  · obtain ⟨s, hGs, -, hss, hdis⟩ := hbi.libFix
    have hG : G ⊆ x.seen := hGs.trans hss
    exact ⟨hG.trans hsl, hFx, hG, Finset.disjoint_of_subset_left hGs hdis⟩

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

theorem proof_lz_chain_gate (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') (f : Bool)
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q}
    (h : Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) w w')
    (hG : G ⊆ w.1) (hI : LzInv F G (lzOf w.2.2)) :
    Relation.ReflTransGen
        (fun a b => (sys M sem ((Env.lazyOf M sem E G Rs F).gate
          fun q => F (lzOf q).env.env)).move a false b)
        (w.1, w.2.1, (w.2.2, f)) (w'.1, w'.2.1, (w'.2.2, f)) ∧
      G ⊆ w'.1 ∧ LzInv F G (lzOf w'.2.2) := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hG, hI⟩
  | tail _ hm ih =>
    obtain ⟨hc, hG', hI'⟩ := ih
    have h1 := proof_sfw_gate_move_ok (M := M) (sem := sem) (fun q => F (lzOf q).env.env) f hm hI'.1
    rw [Bool.or_false] at h1
    exact ⟨hc.tail h1, proof_lz_move_inv hFeq hstuck hm hG' hI'⟩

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

theorem proof_fwd_lazy_fut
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
      (l₀.1, l₀.2.1, (l₀.2.2, false)) := by
  let Lz := Env.lazyOf M sem E G Rs F
  let okL : Lz.Q → Prop := fun q => F (lzOf q).env.env
  let okR : (Env.goOn M sem E F d).Q → Prop := fun x => F x.2.2.env
  let Kp := sfwKeep ((sys M sem ((Env.goOn M sem E F d).gate okR)).into P)
    fun v v' => RealTrOk Jr (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1)
  let SSA.Pool.RelRev : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Env.goOn M sem E F d).gate okR).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Lz.gate okL).Q → Prop :=
    fun v w => ∃ θ pre gh x, R θ pre gh x (v.1, v.2.1, v.2.2.1) (w.1, w.2.1, w.2.2.1) ∧
      w.2.2.2 = v.2.2.2 ∧ (sys M sem Lz).Reach l₀ (w.1, w.2.1, w.2.2.1)
  have hchain : ∀ a b, Relation.ReflTransGen
      (fun a b => (sys M sem (Lz.gate okL)).move a false b) a b →
      (sys M sem (Lz.gate okL)).Reach a b :=
    fun _ _ h => Sys.rtg_mono (fun _ _ h => Or.inr ⟨false, h⟩) h
  have hchain' : ∀ a b, Relation.ReflTransGen (fun a b => (sys M sem Lz).move a false b) a b →
      (sys M sem Lz).Reach a b :=
    fun _ _ h => Sys.rtg_mono (fun _ _ h => Or.inr ⟨false, h⟩) h

  have T1 : ∀ v w v', SSA.Pool.RelRev v w → Kp.step v v' →
      ∃ w', (sys M sem (Lz.gate okL)).step w w' ∧ SSA.Pool.RelRev v' w' := by
    rintro ⟨D, σ, q, b⟩ ⟨Dl, σl, ql, bl⟩ ⟨D', σ', q', b'⟩ ⟨θ, pre, gh, x, hR, hb, hreach⟩
      ⟨⟨hs, -⟩, hok⟩
    obtain ⟨u', hs', hu'⟩ := (gate_sim (M := M) (sem := sem) (E₀ := Env.goOn M sem E F d)
      okR).step _ _ _ rfl hs
    have hbb : b' = b := gate_step_flag hs
    subst hu'
    obtain ⟨θ', gh', l', hl, -, -, hR'⟩ := hstep θ pre gh x _ _ _ hR hs' (hsafe _ hreach)
      fun h => hok.2.2.1 (hok.2.1 h)
    refine ⟨(l'.1, l'.2.1, (l'.2.2, bl)), proof_sfw_gate_step (M := M) (sem := sem) _ bl hl,
      θ', pre, gh', x, hR', ?_, hreach.trans (Sys.Reach.step hl)⟩
    simp only at hb ⊢
    rw [hb, hbb]

  have T2 : ∀ v w v' (acc : Bool), SSA.Pool.RelRev v w → Kp.move v acc v' →
      ∃ w₁ w', (sys M sem (Lz.gate okL)).move w acc w₁ ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Lz.gate okL)).move a false b) w₁ w' ∧
        SSA.Pool.RelRev v' w' := by
    rintro ⟨D, σ, q, b⟩ ⟨Dl, σl, ql, bl⟩ ⟨D', σ', q', b'⟩ acc ⟨θ, pre, gh, x, hR, hb, hreach⟩
      ⟨⟨hm, -⟩, hok⟩
    have hm' := proof_sfw_gate_move_proj hm
    have hbb : b' = (b || acc) := gate_move_flag hm
    simp only at hb hbb hm'
    obtain ⟨θ', pre', gh', x', s, l', hls, hch, hθ, hR'⟩ :=
      hmove θ pre gh x _ _ _ acc hR hm' hok.2.2.2 hok.1 hok.2.1 hok.2.2.1
    have hreach' : (sys M sem Lz).Reach l₀ l' :=
      (hreach.trans (Sys.Reach.move hls)).trans (hchain' _ _ hch)
    cases b with
    | true =>
      subst hb
      refine ⟨(s.1, s.2.1, (s.2.2, true)), (l'.1, l'.2.1, (l'.2.2, true)),
        proof_sfw_gate_move_true (M := M) (sem := sem) _ hls,
        proof_sfw_gate_chain_true (M := M) (sem := sem) _ hch, θ', pre', gh', x', hR', ?_, hreach'⟩
      simp only
      rw [hbb]
      rfl
    | false =>
      subst hb
      rcases proof_sfw_gate_keep_or hm rfl with hkeep | hokR
      · have hlz : KeepsInr (Dl, σl, ql).2.1 s.2.1 ∧
            Relation.ReflTransGen (fun a b => (sys M sem Lz).move a false b ∧
              KeepsInr a.2.1 b.2.1) s l' := by
          by_cases hout : σ'.out = σ.out
          · obtain ⟨h1, h2⟩ :=
              fwd_out_kept (hat _ _ _ _ _ _ hR) (hat _ _ _ _ _ _ hR') hls hch hout
            refine ⟨fun s₀ x₀ r₀ h => by rw [h1]; exact h, ?_⟩
            refine Sys.rtg_mono (fun a b h => ⟨h.1, fun s₀ x₀ r₀ h' => ?_⟩) h2
            rw [h.2]; exact h'
          · exact hcont E own G Rs F θ θ' pre pre' gh gh' x x' _ _ _ s l' acc
              (hat _ _ _ _ _ _ hR) (hat _ _ _ _ _ _ hR') hm' hθ hout hkeep hls hch
        refine ⟨(s.1, s.2.1, (s.2.2, false || acc)), (l'.1, l'.2.1, (l'.2.2, false || acc)),
          proof_sfw_gate_move_keep (M := M) (sem := sem) _ false hls hlz.1,
          proof_sfw_gate_chain_keep (M := M) (sem := sem) _ _ hlz.2, θ', pre', gh', x', hR', ?_,
          hreach'⟩
        simp only
        rw [hbb]
      · have hw := (hat _ _ _ _ _ _ hR).toFwdAtW
        obtain ⟨hG, hI⟩ := FwdAtW.proof_lzInv hFeq hw hokR
        have h1 := proof_sfw_gate_move_ok (M := M) (sem := sem) okL false hls hI.1
        obtain ⟨hG', hI'⟩ := proof_lz_move_inv hFeq hstuck hls hG hI
        obtain ⟨hc, -, -⟩ := proof_lz_chain_gate hFeq hstuck (false || acc) hch hG' hI'
        refine ⟨_, _, h1, hc, θ', pre', gh', x', hR', ?_, hreach'⟩
        simp only
        rw [hbb]
  have hreach : ∀ v w v', SSA.Pool.RelRev v w → Kp.Reach v v' →
      ∃ w', (sys M sem (Lz.gate okL)).Reach w w' ∧ SSA.Pool.RelRev v' w' := by
    intro v w v' hR hr
    refine Sys.reach_of (fun v w v' hR ht => ?_) hR hr
    rcases ht with hs | ⟨acc, hm⟩
    · obtain ⟨w', hw', hR'⟩ := T1 v w v' hR hs
      exact ⟨w', Sys.Reach.step hw', hR'⟩
    · obtain ⟨w₁, w', hw₁, hw', hR'⟩ := T2 v w v' acc hR hm
      exact ⟨w', (Sys.Reach.move hw₁).trans (hchain _ _ hw'), hR'⟩
  have hR0 : SSA.Pool.RelRev (r₀.1, r₀.2.1, (r₀.2.2, false)) (l₀.1, l₀.2.1, (l₀.2.2, false)) :=
    ⟨θ₀, pre₀, gh₀, x₀, h0, rfl, Sys.Reach.refl _⟩
  have hFQ : ∀ v w, SSA.Pool.RelRev v w → goFQ F v → lzFQ F w := by
    rintro v w ⟨θ, pre, gh, x, hR, -, -⟩ hF
    exact FwdAtW.proof_lzFQ hFeq (hat _ _ _ _ _ _ hR).toFwdAtW hF w.2.2.2
  rcases hfut with ⟨v, h1, h2, h3⟩ | hi | ⟨v, h1, h2, h3⟩
  · obtain ⟨w, hw, hRw⟩ := hreach _ _ _ hR0 h1
    refine Or.inl ⟨w, hw, hFQ v w hRw h2, ?_⟩
    refine Sys.div_of (U := Kp) (R := SSA.Pool.RelRev) (fun v w v' hR hs => T1 v w v' hR hs) ?_ hRw h3
    rintro v w ⟨θ, pre, gh, x, hR, -, -⟩ hb
    exact FwdAtW.proof_atBot (hat _ _ _ _ _ _ hR).toFwdAtW hb
  · refine Or.inr (Or.inl (Sys.inf_of_weak (R := SSA.Pool.RelRev) hreach ?_ hR0 hi))
    intro v w v' hR hm
    obtain ⟨w₁, w', hw₁, hw', hR'⟩ := T2 v w v' true hR hm
    exact ⟨w, w₁, w', Sys.Reach.refl _, hw₁, hchain _ _ hw', hR'⟩
  · obtain ⟨w, hw, hRw⟩ := hreach _ _ _ hR0 h1
    refine Or.inr (Or.inr ⟨w, hw, hFQ v w hRw h2, ?_⟩)
    obtain ⟨θ, pre, gh, x, hR, -, -⟩ := hRw
    exact FwdAtW.proof_lzBQ (hat _ _ _ _ _ _ hR).toFwdAtW h3 w.2.2.2

end

end SSA.V76b54c82.SC.Pool
