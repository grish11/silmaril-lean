module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrRealA.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KStepFr.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMergeB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFrRealA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Colours Colours.mem_pool Env.liberal LibSt Rd Rounds)
open _root_.SSA.V76b54c82.SC.Pool (BStep.merge_names opqEarlyOk opqEnvOk opqThrOk')
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

theorem proof_mfr_drop_ex {α : Type*} (L : List α) (i : ℕ) (P : α → Prop) :
    (∃ p ∈ L.drop (i + 1), P p) ↔ ∃ (j : ℕ) (hj : j < L.length), i < j ∧ P L[j] := by
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_drop] at hP
    simp only [List.length_drop] at hk
    exact ⟨i + 1 + k, by omega, by omega, hP⟩
  · rintro ⟨j, hj, hij, hP⟩
    refine ⟨L[j], ?_, hP⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - (i + 1), by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega

theorem proof_mfr_later_idx {α : Type*} (L : List α) (Q : α → List α → Prop)
    (h : ∀ (i : ℕ) (hi : i < L.length), Q L[i] (L.drop (i + 1))) :
    ∀ (L₁ L₂ : List α) (p : α), L = L₁ ++ p :: L₂ → Q p L₂ := by
  intro L₁ L₂ p hL
  have hi : L₁.length < L.length := by rw [hL]; simp
  have h1 := h L₁.length hi
  have hp : L[L₁.length] = p := by subst hL; simp
  have h2 : L.drop (L₁.length + 1) = L₂ := by subst hL; simp
  rw [hp, h2] at h1
  exact h1

theorem proof_mfr_idx_later {α : Type*} (L : List α) (Q : α → List α → Prop)
    (h : ∀ (L₁ L₂ : List α) (p : α), L = L₁ ++ p :: L₂ → Q p L₂) :
    ∀ (i : ℕ) (hi : i < L.length), Q L[i] (L.drop (i + 1)) := by
  intro i hi
  apply h (L.take i)
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem proof_mfr_later_abs {𝔸 : Type*} [DecidableEq 𝔸] {len i : ℕ} {P P' : ℕ → Finset 𝔸}
    {U U' R R' : Finset 𝔸} {t : 𝔸} (hi : i < len)
    (hcov : ∀ a ∈ U, (∃ j < len, a ∈ P j) ∨ a = t)
    (hcov' : ∀ a ∈ U', (∃ j < len, a ∈ P' j) ∨ a = t)
    (hmem : ∀ j < len, P j ⊆ U) (hmem' : ∀ j < len, P' j ⊆ U')
    (hap : ∀ j < len, ∀ k < len, j ≠ k → Disjoint (P j) (P k))
    (hap' : ∀ j < len, ∀ k < len, j ≠ k → Disjoint (P' j) (P' k))
    (hsame : ∀ j ≤ i, P' j = P j) (htU : t ∈ U) (htU' : t ∈ U')
    (hR : ∀ a, a ∈ R ↔ (∃ j < len, i < j ∧ a ∈ P j) ∨ (a = t ∧ ∀ j < len, t ∉ P j))
    (hR' : ∀ a, a ∈ R' ↔ a ∈ U' ∧ a ∉ P' i ∧ (a ∈ U → a ∉ P i → a ∈ R)) :
    ∀ a, a ∈ R' ↔ (∃ j < len, i < j ∧ a ∈ P' j) ∨ (a = t ∧ ∀ j < len, t ∉ P' j) := by

  have hlow : ∀ a k, k < len → k < i → a ∈ P k → ∀ j < len, i < j → a ∉ P j ∧ a ∉ P' j := by
    intro a k hk hki ha j hj hij
    refine ⟨fun h => Finset.disjoint_left.1 (hap k hk j hj (by omega)) ha h, fun h => ?_⟩
    rw [← hsame k hki.le] at ha
    exact Finset.disjoint_left.1 (hap' k hk j hj (by omega)) ha h

  have hRin : ∀ a, a ∈ U → a ∉ P i → (∀ k < len, k < i → a ∉ P k) → a ∈ R := by
    intro a haU hai hlo
    rw [hR]
    by_cases hk : ∃ k < len, a ∈ P k
    · obtain ⟨k, hk, hak⟩ := hk
      rcases lt_trichotomy k i with hki | rfl | hik
      · exact absurd hak (hlo k hk hki)
      · exact absurd hak hai
      · exact Or.inl ⟨k, hk, hik, hak⟩
    · push Not at hk
      rcases hcov a haU with ⟨k, hk', hak⟩ | rfl
      · exact absurd hak (hk k hk')
      · exact Or.inr ⟨rfl, hk⟩
  intro a
  rw [hR']
  constructor
  · rintro ⟨haU', hai', himp⟩
    by_cases hex : ∃ j < len, a ∈ P' j
    · obtain ⟨j, hj, haj⟩ := hex
      rcases lt_trichotomy j i with hji | rfl | hij
      · exfalso
        have haj' : a ∈ P j := by rw [← hsame j hji.le]; exact haj
        have haU : a ∈ U := hmem j hj haj'
        have hai : a ∉ P i := fun h =>
          Finset.disjoint_left.1 (hap j hj i hi (by omega)) haj' h
        rcases (hR a).1 (himp haU hai) with ⟨k, hk, hik, hak⟩ | ⟨rfl, hnone⟩
        · exact (hlow a j hj hji haj' k hk hik).1 hak
        · exact hnone j hj haj'
      · exact absurd haj hai'
      · exact Or.inl ⟨j, hj, hij, haj⟩
    · push Not at hex
      rcases hcov' a haU' with ⟨k, hk, hak⟩ | rfl
      · exact absurd hak (hex k hk)
      · exact Or.inr ⟨rfl, hex⟩
  · rintro (⟨j, hj, hij, haj⟩ | ⟨rfl, hnone⟩)
    · refine ⟨hmem' j hj haj, fun h => Finset.disjoint_left.1 (hap' i hi j hj (by omega)) h haj,
        fun haU hai => hRin a haU hai fun k hk hki hak => ?_⟩
      exact (hlow a k hk hki hak j hj hij).2 haj
    · refine ⟨htU', hnone i hi, fun haU hai => hRin a haU hai fun k hk hki hak => ?_⟩
      rw [← hsame k hki.le] at hak
      exact hnone k hk hak

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_mfr_step_out_new {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {a : 𝔸} (ha : a ∈ σ'.out.dom) (hna : a ∉ σ.out.dom) :
    ∃ x p, σ.pool.val s = some (Tree.ret x, p) := by
  cases h with
  | ret ht => exact ⟨_, _, ht⟩
  | _ => exact absurd ha hna

theorem proof_mfr_step_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ')
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
      (p : Part 𝔸 W Fml), σ.pool.val s ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (ho : σ'.out.val s = none) : s ∈ σ'.pool.dom := by
  cases h with
  | ret ht =>
    simp only [Cfg.putOut, Cfg.dropThr, FMap.val_insert_self] at ho
    cases ho
  | stop ht => exact absurd ht (hns _ _)
  | stopRest ht => exact absurd ht (hns _ _)
  | _ => simp [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.dom_insert]

theorem proof_mfr_bstep_ret {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') {y : X} {p : Part 𝔸 W Fml}
    (hs : σ₂.pool.val s = some (Tree.ret y, p)) : σ₂'.out.val s = some (y, p) := by
  have bad : ∀ {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
      {p' : Part 𝔸 W Fml}, σ₂.pool.val s ≠ some (Tree.node a κ, p') := fun h' =>
    Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (hs.symm.trans h')))
  cases h with
  | ret ht =>
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain rfl := Tree.ret_inj h1
    simp [Cfg.putOut, Cfg.dropThr, FMap.val_insert_self]
  | base h1 => exact (bad h1).elim
  | fork h1 => exact (bad h1).elim
  | stop h1 => exact (bad h1).elim
  | stopRest h1 => exact (bad h1).elim
  | node h1 hn => cases hn <;> exact (bad h1).elim

theorem proof_mfr_move_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hl : ∀ s x p o, l ≠ .cont s x p o) : σ'.out = σ.out := by
  cases h with
  | quiet _ => rfl
  | node _ _ => rfl
  | cont _ _ _ => exact absurd rfl (hl _ _ _ _)

theorem proof_mfr_bsEnv_pool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {E₀ : SSA.Pool.Env 𝔸 W Fml X} {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E₀.Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem E₀ x B N l acc x') :
    x'.1.pool = x.1.pool := by
  cases h <;> rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
  {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}

theorem proof_mfr_frel_dom {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) (a : 𝔸) :
    a ∈ v.2.2.1.pool.dom ↔ a ∈ u.2.1.pool.dom ∧ a ∉ v.2.1.pool.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    show a ∈ σ₂.pool.dom ↔ a ∈ σ.pool.dom ∧ a ∉ σ₁.pool.dom
    rw [hsp.pool.mem_dom, ← hP.pool.dom_eq]
    have hdj := hsp.pool.disjoint
    constructor
    · intro h
      exact ⟨Or.inr h, fun h' => Finset.disjoint_left.1 hdj h' h⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1

theorem proof_mfr_frel_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) {a : 𝔸} (ha : a ∈ v.2.1.pool.dom) :
    a ∈ u.2.1.pool.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    have ha' : a ∈ ρ₁.pool.dom := by
      rw [hP.pool.dom_eq]
      exact ha
    exact hsp.pool_sub_left ha'

theorem proof_mfr_frel_fits {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) : Fits sem v.2.1 v.2.2.2.1 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp hside hfit _ _ =>
    obtain ⟨z, hF⟩ := hfit
    exact ⟨z, hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_mfr_mvRd {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (h : MfrCore sem M E F c K e'.2 r r') (he : e'.1 = e.1)
    (hJ : ∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p)
    (ho : r'.2.2.1.out = FMap.empty)
    (hkp : r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty)
    (ho' : r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) :
    MFMvRd M sem E F c Jr K e e' r r' := by
  obtain ⟨B, N, lb, z, acc, h1, hF, hmv, hMv, hfit, hd, hK, hO⟩ := h
  obtain ⟨r1, r2, r3⟩ := r'
  simp only at h1
  subst h1
  exact ⟨he, r.1, r.2.1, r2, r.2.2, r3, B, N, lb, z, acc, rfl, rfl, hF, hmv, hMv, hfit, hd, hK, hO,
    hJ, ho, hkp, ho'⟩

theorem proof_mfr_opq_thr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hW : NomSepAlg.W1 𝔸 W) (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    (hpo : Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom) (htk : e.2.2.2.1.2.2.2.dom ⊆ e.1)
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml (Y ⊕ A)}
    {l₀ : MvLbl 𝔸 W Fml Y}
    (hF : FitsAt sem e.2.1 e.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hst : BStep M sem e.2.2.1 s B N l₀ σ₂')
    (hg₁' : BigJoin (σ₂'.part ((Env.liberal M sem E F).part e.2.2.2.2)) σ₂'.slots g₁')
    (hmv : Move sem e.2.1 e.2.2.2.1 l σ₁' g₁') (hfit : Fits sem σ₁' g₁')
    (hd : Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    (s ∈ r.2.2.1.pool.dom → ∃ r', MfrCore sem M E F c (MFKR M sem E F c)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) r r' ∧
      ∀ a, a ∈ r'.2.2.1.pool.dom ↔
        a ∈ σ₂'.pool.dom ∧ (a ∈ e.2.2.1.pool.dom → a ∈ r.2.2.1.pool.dom)) ∧
    (s ∉ r.2.2.1.pool.dom → ∃ r', MfrCore sem M E F c (MFKE M sem E F c)
        (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', e.2.2.2.2)) r r' ∧
      r'.2.2.1 = r.2.2.1) := by
  obtain ⟨ρ, B₀, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  obtain ⟨eD, eσ, σ₂, g₁, o⟩ := e
  simp only at hsub hpool hrest hsp hbj hg₁ hpo htk hF hst hg₁' hmv hd ⊢
  subst hpool hrest
  have hd' : Disjoint B (rD ∪ supp (𝔸 := 𝔸) z.1) :=
    Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
  have hBn : Disjoint B g₁.2.2.2.dom :=
    Finset.disjoint_of_subset_right (htk.trans Finset.subset_union_left) hd
  have hsub' : rD ∪ N ∪ supp (𝔸 := 𝔸) z.1 ⊆ eD ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
    Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
      (Finset.Subset.refl _)
  constructor
  · intro hs
    obtain ⟨ρ', hsp', hst', hprod⟩ :=
      opqThrOk' F σ₂ ρ B₀ σ₂' gB g₁ g₁' o s B N l₀ hsp hbj hg₁ hs hst hg₁' hpo hBn
    refine ⟨(rD ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', (ρ', g₁', _)),
      ⟨B, N, l, z, false, rfl, hF, Or.inl ⟨RsThr.thr hl (BsThr.mk hst' hprod), fun h => by cases h⟩,
        hmv, hfit, hd', ⟨l₀, hl, BsThr.mk hst' hprod⟩, ρ', B₀, gB, hsp', hbj, hsub', rfl, rfl⟩,
      fun a => ?_⟩
    show a ∈ ρ'.pool.dom ↔ a ∈ σ₂'.pool.dom ∧ (a ∈ σ₂.pool.dom → a ∈ ρ.pool.dom)
    constructor
    · intro ha
      refine ⟨hsp'.pool_sub_left ha, fun ha₂ => ?_⟩
      rcases hsp.pool.mem_dom.1 ha₂ with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.1 hsp'.pool.disjoint ha)
    · rintro ⟨ha, himp⟩
      rcases hsp'.pool.mem_dom.1 ha with h | h
      · exact h
      · exact absurd (himp (hsp.pool_sub_right h))
          (Finset.disjoint_right.1 hsp.pool.disjoint h)
  · intro hs
    have hsm : s ∈ σ₂.pool.dom := by
      cases hst <;> exact FMap.mem_dom_of_eq_some (by assumption)
    have hsB : s ∈ B₀.pool.dom := by
      rcases hsp.pool.mem_dom.1 hsm with h | h
      · exact absurd h hs
      · exact h
    obtain ⟨B', gB', hsp', hgB', hbe⟩ :=
      opqEarlyOk F σ₂ ρ B₀ σ₂' gB g₁ g₁' o s B N l₀ false hsp hbj hg₁ hsB hst hg₁' hpo hBn
        (fun h => by cases h)
    refine ⟨(rD ∪ B ∪ supp (𝔸 := 𝔸) z.1, σ₁', (ρ, g₁', _)),
      ⟨B, B, l, z, false, rfl, hF, Or.inr ⟨l₀, hl, hbe⟩, hmv, hfit, hd', ⟨l₀, hl, hbe⟩, ρ, B', gB',
        hsp', hgB', ?_, rfl, rfl⟩, rfl⟩
    exact Finset.union_subset_union (Finset.union_subset_union hsub (hst.made_subset hW))
      (Finset.Subset.refl _)

theorem proof_mfr_opq_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸} {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hN : (Env.liberal M sem E F).Named G) (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A)} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hF : FitsAt sem e.2.1 e.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbs : BsEnv sem (Env.liberal M sem E F) e.2.2 B N l₀ acc x')
    (hmv : Move sem e.2.1 e.2.2.2.1 l σ₁' x'.2.1) (hfit : Fits sem σ₁' x'.2.1)
    (hd : Disjoint B (e.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ r', MfrCore sem M E F c (MFKE M sem E F c) (e.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') r r' ∧
      r'.2.2.1.pool = r.2.2.1.pool := by
  obtain ⟨ρ, B₀, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  obtain ⟨eD, eσ, σ₂, g₁, o⟩ := e
  obtain ⟨σ₂', g₁', o'⟩ := x'
  simp only at hsub hpool hrest hsp hbj hg₁ hF hbs hmv hfit hd ⊢
  subst hpool hrest
  have hd' : Disjoint B (rD ∪ supp (𝔸 := 𝔸) z.1) :=
    Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
  obtain ⟨ρ', B', gB', hsp', hgB', hbe⟩ :=
    opqEnvOk F σ₂ ρ B₀ σ₂' gB g₁ g₁' o o' B N l₀ acc hsp hbj hg₁ hbs
  refine ⟨(rD ∪ B ∪ supp (𝔸 := 𝔸) z.1, σ₁', (ρ', g₁', _)),
    ⟨B, B, l, z, acc, rfl, hF, Or.inr ⟨l₀, hl, hbe⟩, hmv, hfit, hd', ⟨l₀, hl, hbe⟩, ρ', B', gB',
      hsp', hgB', ?_, rfl, rfl⟩, proof_mfr_bsEnv_pool hbe⟩
  exact Finset.union_subset_union (Finset.union_subset_union hsub (hbs.known hN))
    (Finset.Subset.refl _)

theorem proof_mfr_stRd {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e.2 r) {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hF : FitsAt sem e.2.2.1 e.2.2.2.2.1 z) (hst : Step M sem e.2.2.1 e.2.2.2.2.1 s B N e'.2.2.1)
    (hd : Disjoint B (e.2.1 ∪ supp (𝔸 := 𝔸) z.1))
    (h1 : e'.2.1 = e.2.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1) (h2 : e'.2.2.2 = e.2.2.2) (he : e'.1 = e.1)
    (ho : e'.2.2.1.out = FMap.empty) :
    MFStRd M sem E F c s e e' r (r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, e'.2.2.1, r.2.2) := by
  obtain ⟨hstep, hF', hst', hd', hO'⟩ := sf_opq_step hO hF hst hd h1 h2
  exact ⟨he, hstep, ⟨B, N, z, hF', hst', hd', rfl, rfl⟩, hO', fun _ => ho⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {F₀ : E₀.Q → Prop}

theorem proof_mfr_merge_thr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ₁' : Cfg 𝔸 S W Fml Z} {σ₂' : Cfg 𝔸 S W Fml Y} {g₁' z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF : FitsAt sem v.2.1 v.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbs : BStep M sem v.2.2.1 s B N l₀ σ₂')
    (hside' : BigJoin (σ₂'.part (E₀.part v.2.2.2.2)) σ₂'.slots g₁')
    (hacc : acc = true → F₀ v.2.2.2.2)
    (hmv : Move sem v.2.1 v.2.2.2.1 l σ₁' g₁') (hfit₁ : Fits sem σ₁' g₁')
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (N' N₀ : Finset 𝔸),
      FitsAt sem u.2.1 (E₀.part u.2.2) z ∧ Step M sem u.2.1 (E₀.part u.2.2) s B N' σ' ∧
      Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ BStep M sem v.2.2.1 s B N₀ l₀ σ₂' ∧ N₀ ⊆ N ∧
      v.2.2.2.2 = u.2.2 ∧
      (sys M sem (E₀.resume M sem d F₀)).move v acc
        (v.1 ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', v.2.2.2.2)) ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σ', u.2.2)
        (v.1 ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', v.2.2.2.2)) := by
  obtain ⟨Du, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₀⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
  simp only at hP hJ hDD hsubD hG hpids hF hbs hside' hacc hmv hd ⊢
  cases hJ with
  | mk hsp hside hfit hsub hids =>
  obtain ⟨z₀, hF₀⟩ := hfit
  have hFu : FitsAt sem σ (E₀.part q) z := hsp.fitsAt_of_left hside hF₀.out (hP.fitsAt hF)
  have hD₁ : D₁ ⊆ Du ∪ supp (𝔸 := 𝔸) z.1 := hsubD z hFu
  have hdu : Disjoint B (Du ∪ supp (𝔸 := 𝔸) z.1) :=
    hd.mono_right (Finset.union_subset_union_left hDD)
  obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmv.rel hP
  obtain rfl := lrel_noRes_func hl hl'
  obtain ⟨z₁, hz₁⟩ := hfit₁
  have hfitρ : Fits sem ρ₁' g₁' := ⟨z₁, hP'.fitsAt hz₁⟩
  obtain ⟨σ', N', N₀, hs', hsp', hb₀, hN₀, hN₀', hN'⟩ :=
    BStep.merge_names hW hM hbs hside' hmY hfitρ hsp hside hFu
      (hd.mono_right Finset.subset_union_right)
  have hstep : (sys M sem E₀).step (Du, σ, q) (Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1, σ', q) :=
    EStep.mk hFu hs' hdu
  have hmr : (E₀.resume M sem d F₀).move (σ₂, g₁, q) B N₀ l acc (σ₂', g₁', q) :=
    Or.inl ⟨RsThr.thr hl (BsThr.mk hb₀ hside'), hacc⟩
  have hv : (sys M sem (E₀.resume M sem d F₀)).move (D₁, σ₁, (σ₂, g₁, q)) acc
      (D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1, σ₁', (σ₂', g₁', q)) :=
    EMove.mk (part := (E₀.resume M sem d F₀).part)
      (mv := fun q B N l q' => (E₀.resume M sem d F₀).move q B N l acc q') hF hmr hmv
      ⟨z₁, hz₁⟩ hd
  have hvu : D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1 ⊆ Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1 :=
    Finset.union_subset (Finset.union_subset
      (hD₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
      (hN₀'.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
      Finset.subset_union_right
  have huv : Du ∪ N' ∪ supp (𝔸 := 𝔸) z.1 ⊆ D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1 :=
    Finset.union_subset (Finset.union_subset
      (hDD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (hN'.trans (Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left)
        Finset.subset_union_right)))
      Finset.subset_union_right
  have hids₂ : σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1 :=
    hb₀.ids.trans ((Finset.union_subset_union_left hids).trans Finset.subset_union_left)
  have hpids' : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁ ∪ N₀ ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    rw [hmv.ids.1] at ha
    exact Finset.subset_union_left (Finset.subset_union_left (hpids
      ((Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
        fun h => Finset.mem_union_right _ (hmv.ids.2 h))))
  exact ⟨σ', N', N₀, hFu, hs', hdu, hb₀, hN₀, rfl, hv, ρ₁', hP',
    JRel.mk hsp' hside' (hs'.fits ⟨z, hFu⟩) (Finset.Subset.refl _) hids₂, huv,
    fun _ _ => hvu.trans Finset.subset_union_left, hG.step hstep, hpids'⟩

theorem proof_mfr_merge_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {E₀ : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E₀.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    {σ₁' : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q} {z : Part 𝔸 W Fml}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : FRelOf sem E₀ (Sound M sem E₀) d u v)
    (hF : FitsAt sem v.2.1 v.2.2.2.1 z) (hl : LRel NoRes l l₀)
    (hbe : BsEnv sem E₀ v.2.2 B N l₀ acc x')
    (hmv : Move sem v.2.1 v.2.2.2.1 l σ₁' x'.2.1) (hfit₁ : Fits sem σ₁' x'.2.1)
    (hd : Disjoint B (v.1 ∪ supp (𝔸 := 𝔸) z.1)) :
    ∃ (σ' : Cfg 𝔸 S W Fml Y) (l' : MvLbl 𝔸 W Fml Y),
      FitsAt sem u.2.1 (E₀.part u.2.2) z ∧ E₀.move u.2.2 B N l' acc x'.2.2 ∧
      Move sem u.2.1 (E₀.part u.2.2) l' σ' (E₀.part x'.2.2) ∧ Fits sem σ' (E₀.part x'.2.2) ∧
      Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) z.1) ∧
      (sys M sem (E₀.resume M sem d F₀)).move v acc (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') ∧
      FRelOf sem E₀ (Sound M sem E₀) d (u.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', x'.2.2)
        (v.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') := by
  obtain ⟨Du, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₀⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
  simp only at hP hJ hDD hsubD hG hpids hF hbe hmv hd ⊢
  cases hJ with
  | mk hsp hside hfit hsub hids =>
  obtain ⟨z₀, hF₀⟩ := hfit
  have hFu : FitsAt sem σ (E₀.part q) z := hsp.fitsAt_of_left hside hF₀.out (hP.fitsAt hF)
  have hD₁ : D₁ ⊆ Du ∪ supp (𝔸 := 𝔸) z.1 := hsubD z hFu
  have hdu : Disjoint B (Du ∪ supp (𝔸 := 𝔸) z.1) :=
    hd.mono_right (Finset.union_subset_union_left hDD)
  have hpids' : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 := by
    intro a ha
    rw [hmv.ids.1] at ha
    exact Finset.subset_union_left (Finset.subset_union_left (hpids
      ((Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
        fun h => Finset.mem_union_right _ (hmv.ids.2 h))))
  obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmv.rel hP
  obtain rfl := lrel_noRes_func hl hl'
  have hsame : D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 ⊆ Du ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
      Du ∪ N ∪ supp (𝔸 := 𝔸) z.1 ⊆ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
    ⟨Finset.union_subset (Finset.union_subset
        (hD₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right,
      Finset.union_subset_union_left (Finset.union_subset_union_left hDD)⟩
  have hmr : (E₀.resume M sem d F₀).move (σ₂, g₁, q) B N l acc x' := Or.inr ⟨_, hl, hbe⟩
  have hv : (sys M sem (E₀.resume M sem d F₀)).move (D₁, σ₁, (σ₂, g₁, q)) acc
      (D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ₁', x') :=
    EMove.mk (part := (E₀.resume M sem d F₀).part)
      (mv := fun q B N l q' => (E₀.resume M sem d F₀).move q B N l acc q') hF hmr hmv hfit₁ hd
  have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
    hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  cases hbe with
  | @env _ _ g₁' _ q' _ _ _ _ hmE hnew hok hside' =>
    obtain ⟨σ', hmv', hsp'⟩ := hmY.merge_env hok hnew hsp hside hside'
    obtain ⟨z', hz'⟩ := hfit₁
    have hF' := hsp'.fitsAt_of_left hside' (hmv'.out_disj hF₀.out) (hP'.fitsAt hz')
    have hmu : (sys M sem E₀).move (Du, σ, q) acc (Du ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') :=
      EMove.mk hFu hmE hmv' ⟨z', hF'⟩ hdu
    exact ⟨σ', _, hFu, hmE, hmv', ⟨z', hF'⟩, hdu, hv, ρ₁', hP',
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', hsame.2,
      fun _ _ => hsame.1.trans Finset.subset_union_left, hG.move hmu, hpids'⟩
  | @take _ _ _ q' _ _ _ s x r r'' hmE ho₂ hr hj hside' =>
    obtain ⟨rfl, -⟩ := hmY.quiet_inv
    have hsm₂ : s ∈ σ₂.out.dom := FMap.mem_dom_of_eq_some ho₂
    have hsp' := (hsp.dropOut_right (hsp.out.left_none ho₂)).dropTok_right
      (hsp.tokL s (Finset.mem_union_right _ hsm₂))
    rw [hsp.tok_right_out hsm₂] at hmE
    rw [hsp.tokPart_right_out hsm₂] at hr
    obtain ⟨z', hz'⟩ := hfit₁
    have hF' := hsp'.fitsAt_of_left hside'
      (hF₀.out.mono_right (Finset.erase_subset _ _)) (hP'.fitsAt hz')
    have hmv' : Move sem σ (E₀.part q) (.cont s x r (σ.tok.val s)) ((σ.dropOut s).dropTok s)
        (E₀.part q') := Move.cont (hsp.out.right ho₂) hr hj
    have hmu : (sys M sem E₀).move (Du, σ, q) acc
        (Du ∪ N ∪ supp (𝔸 := 𝔸) z.1, (σ.dropOut s).dropTok s, q') :=
      EMove.mk hFu hmE hmv' ⟨z', hF'⟩ hdu
    refine ⟨_, _, hFu, hmE, hmv', ⟨z', hF'⟩, hdu, hv, ρ₁', hP',
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_, hsame.2,
      fun _ _ => hsame.1.trans Finset.subset_union_left, hG.move hmu, hpids'⟩
    exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
      hids'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A Q : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem proof_mfrP_lt {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {Q : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
    {L : List (Rd 𝔸 S W Fml Y A Q)} {j : ℕ} (h : j < L.length) :
    mfrP L j = L[j].2.2.1.pool.dom := by
  simp [mfrP, List.getElem?_eq_getElem h]

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A Q : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q} {L : List (Rd 𝔸 S W Fml Y A Q)}

theorem proof_mfr_col_apart (hC : Colours t u L) :
    ∀ j < L.length, ∀ k < L.length, j ≠ k → Disjoint (mfrP L j) (mfrP L k) := by
  intro j hj k hk hjk
  rw [proof_mfrP_lt hj, proof_mfrP_lt hk]
  have h := List.pairwise_iff_getElem.1 hC.apart
  rcases Nat.lt_or_gt_of_ne hjk with h' | h'
  · exact h j k hj hk h'
  · exact (h k j hk hj h').symm

theorem proof_mfr_col_cover (hC : Colours t u L) :
    ∀ a ∈ u.2.1.pool.dom, (∃ j < L.length, a ∈ mfrP L j) ∨ a = t := by
  intro a ha
  rcases hC.cover a ha with ⟨e, he, hae⟩ | ⟨h, -⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact Or.inl ⟨j, hj, by rw [proof_mfrP_lt hj]; exact hae⟩
  · exact Or.inr h

theorem proof_mfr_col_last (hC : Colours t u L) : ∀ j < L.length, t ∈ mfrP L j → j + 1 = L.length := by
  intro j hj ht
  by_contra hne
  have hj' : j < L.dropLast.length := by simp only [List.length_dropLast]; omega
  have h := hC.last L.dropLast[j] (List.getElem_mem hj')
  rw [List.getElem_dropLast] at h
  rw [proof_mfrP_lt hj] at ht
  exact h ht

theorem proof_mfr_colours_head {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {Q : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
    {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q}
    {a b : Rd 𝔸 S W Fml Y A Q} {L₀ : List (Rd 𝔸 S W Fml Y A Q)}
    (hC : Colours t u (a :: L₀)) (hb : b.2.2.1.pool = a.2.2.1.pool) : Colours t u (b :: L₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    cases L₀ with
    | nil => simp at he
    | cons x L₁ =>
      rw [List.dropLast_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rw [hb]
        exact hC.last a (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)
      · exact hC.last e (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he)
  · have h := List.pairwise_cons.1 hC.apart
    refine List.pairwise_cons.2 ⟨fun e he => ?_, h.2⟩
    rw [hb]
    exact h.1 e he
  · intro s hs
    rcases hC.cover s hs with ⟨e, he, hse⟩ | h
    · rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl ⟨b, List.mem_cons_self, by rw [hb]; exact hse⟩
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, hse⟩
    · exact Or.inr h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (Rd 𝔸 S W Fml Y A E.Q)}

theorem proof_mfr_rounds_mem (hR : Rounds M sem E c F Mid Sp t o D₀ u L) :
    ∀ j < L.length, mfrP L j ⊆ u.2.1.pool.dom := by
  intro j hj a ha
  rw [proof_mfrP_lt hj] at ha
  exact Colours.mem_pool hR (List.getElem_mem hj) ha

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'} {t : 𝔸} {ot : Option Fml}

theorem proof_mfr_fr {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ps : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q))}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hsd : sd ⊆ G)
    (hR : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u' (Ps.map Prod.fst))
    (hC : Colours t u' (Ps.map Prod.fst))
    (hhead : ∃ p ∈ Ps.head?, ∃ v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
      (v = p.1.2 ∨ (Ps.tail = [] ∧ rs.2.1.out ≠ FMap.empty ∧
        (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2 v)) ∧
      v.1 ⊆ rs.1 ∧ rs.2 = v.2)
    (hlater : ∀ (i : ℕ) (hi : i < Ps.length) (a : 𝔸), a ∈ Ps[i].2.2.2.1.pool.dom ↔
      (∃ (j : ℕ) (hj : j < Ps.length), i < j ∧ a ∈ Ps[j].1.2.2.1.pool.dom) ∨
      (a = t ∧ t ∈ u'.2.1.pool.dom ∧ ∀ (j : ℕ) (hj : j < Ps.length), t ∉ Ps[j].1.2.2.1.pool.dom))
    (htin : t ∈ u'.2.1.pool.dom)
    (hstart : ∀ p ∈ Ps, G ⊆ p.1.1.D ∧
      Supports (↑p.1.1.D : Set 𝔸) (Tree.ret p.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (p.1.1.x, p.1.1.p) ∈ J p.1.1.D) :
    MFFr M sem E own G F Jr J c τ sd t ot u' Ps rs := by
  intro Ls' hmap hok
  have h1 : Ls'.map Prod.fst = Ps.map Prod.fst := by
    rw [← hmap, List.map_map]
    rfl
  have hlen : Ls'.length = Ps.length := by rw [← hmap, List.length_map]
  have hget : ∀ (i : ℕ) (hi : i < Ls'.length),
      Ps[i]'(hlen ▸ hi) = (Ls'[i].1, Ls'[i].2.r) := by
    intro i hi
    simp only [← hmap, List.getElem_map]
  refine ⟨hsd, h1 ▸ hR, h1 ▸ hC, ?_, hok, ?_, htin, ?_⟩
  · obtain ⟨p, hp, v, hv, hv1, hv2⟩ := hhead
    cases Ls' with
    | nil => simp [← hmap] at hp
    | cons p' L' =>
      simp only [← hmap, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      refine ⟨p', rfl, v, ?_, hv1, hv2⟩
      rcases hv with hv | ⟨htl, hro, hst⟩
      · exact Or.inl hv
      · refine Or.inr ⟨?_, hro, hst⟩
        simp only [← hmap, List.map_cons, List.tail_cons, List.map_eq_nil_iff] at htl
        exact htl
  · apply proof_mfr_later_idx Ls' (fun p L₂ => ∀ s : 𝔸, s ∈ p.2.r.2.2.1.pool.dom ↔
      (∃ p' ∈ L₂, s ∈ p'.1.2.2.1.pool.dom) ∨
      (s = t ∧ t ∈ u'.2.1.pool.dom ∧ ∀ p' ∈ Ls', t ∉ p'.1.2.2.1.pool.dom))
    intro i hi a
    have h := hlater i (hlen ▸ hi) a
    rw [hget i hi] at h
    rw [h, proof_mfr_drop_ex Ls' i (fun p' => a ∈ p'.1.2.2.1.pool.dom)]
    refine Iff.or ⟨fun ⟨j, hj, hij, ha⟩ => ⟨j, hlen ▸ hj, hij, by rw [hget j _] at ha; exact ha⟩,
      fun ⟨j, hj, hij, ha⟩ => ⟨j, hlen ▸ hj, hij, by rw [hget j hj]; exact ha⟩⟩
      (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h p' hp' => ?_, fun h j hj => ?_⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
      have := h j (hlen ▸ hj)
      rw [hget j hj] at this
      exact this
    · rw [hget j (hlen ▸ hj)]
      exact h _ (List.getElem_mem _)
  · intro p hp
    exact hstart (p.1, p.2.r) (by rw [← hmap]; exact List.mem_map_of_mem hp)

theorem proof_mfr_opq_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r) : r.2.1 = e.2.1 := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hO
  exact h

theorem proof_mfr_opq_rest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r) :
    (∀ a x, r.2.2.1.pool.val a = some x → e.2.2.1.pool.val a = some x) ∧
    r.2.2.1.out.dom ⊆ e.2.2.1.out.dom := by
  obtain ⟨ρ, B, gB, hsp, -, -, -, hrest⟩ := hO
  rw [hrest]
  exact ⟨fun a x h => hsp.pool.left h, hsp.out_sub_left⟩

theorem proof_mfr_round_thr {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q} {s : 𝔸}
    (hW : NomSepAlg.W1 𝔸 W) (hO : OpaqueRd M sem F c e.2 r)
    (hrel : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u e.2)
    (hyp : RdOpqHyp sem M E F e.2) (hT : MfrThr sem M E F s e e')
    (hrel' : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u'
      e'.2) :
    ∃ r', OpaqueRd M sem F c e'.2 r' ∧
      (s ∈ r.2.2.1.pool.dom → MfrCore sem M E F c (MFKR M sem E F c) e'.2 r r' ∧
        ∀ a, a ∈ r'.2.2.1.pool.dom ↔
          a ∈ e'.2.2.2.1.pool.dom ∧ (a ∈ e.2.2.2.1.pool.dom → a ∈ r.2.2.1.pool.dom)) ∧
      (s ∈ e.2.2.1.pool.dom → MFStRd M sem E F c s e e' r r' ∧ r'.2.2 = r.2.2) ∧
      (s ∉ r.2.2.1.pool.dom → s ∉ e.2.2.1.pool.dom →
        MfrCore sem M E F c (MFKE M sem E F c) e'.2 r r' ∧ r'.2.2.1 = r.2.2.1) := by
  by_cases hsp : s ∈ e.2.2.1.pool.dom
  · obtain ⟨B, N, z, hF, hst, hd, h1, h2⟩ := hT.2.1 hsp
    have ho : e'.2.2.1.out = FMap.empty := sf_fmap_empty (frel_out_none hrel')
    have hS := proof_mfr_stRd hO hF hst hd h1 h2 hT.1 ho
    refine ⟨_, hS.2.2.2.1, fun hsr => ?_, fun _ => ⟨hS, rfl⟩, fun _ h => absurd hsp h⟩
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 hsr
    have h' := FMap.mem_dom_of_eq_some ((proof_mfr_opq_rest hO).1 s x hx)
    exact absurd hsp ((proof_mfr_frel_dom hrel s).1 h').2
  · obtain ⟨B, N, z, l, l₀, σ₂', g₁', hF, hl, hbs, hside', hmv, hd, he2⟩ := hT.2.2 hsp
    have hfit : Fits sem e'.2.2.1 g₁' := by
      have h := proof_mfr_frel_fits hrel'
      rw [he2] at h
      exact h
    obtain ⟨hKR, hKE⟩ :=
      proof_mfr_opq_thr hW hO hyp.2.1 hyp.2.2.1 hyp.2.2.2.1 hF hl hbs hside' hmv hfit hd
    rw [← he2] at hKR hKE
    have hσ₂ : e'.2.2.2.1 = σ₂' := by rw [he2]
    by_cases hsr : s ∈ r.2.2.1.pool.dom
    · obtain ⟨r', hc, hfor⟩ := hKR hsr
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hO'⟩ := id hc
      refine ⟨r', hO', fun _ => ⟨hc, fun a => by rw [hσ₂]; exact hfor a⟩, fun h => absurd h hsp,
        fun h => absurd hsr h⟩
    · obtain ⟨r', hc, hrr⟩ := hKE hsr
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hO'⟩ := id hc
      exact ⟨r', hO', fun h => absurd h hsr, fun h => absurd h hsp, fun _ _ => ⟨hc, hrr⟩⟩

theorem proof_mfr_round_env {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hN : (Env.liberal M sem E F).Named G) (hO : OpaqueRd M sem F c e.2 r)
    (hyp : RdOpqHyp sem M E F e.2) (hT : MfrEnv sem M E F e e')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hrel' : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u'
      e'.2) :
    ∃ r', MfrCore sem M E F c (MFKE M sem E F c) e'.2 r r' ∧
      r'.2.2.1.pool = r.2.2.1.pool := by
  obtain ⟨-, B, N, z, l, l₀, acc, x', hF, hl, hbs, hmv, hd, he2⟩ := hT
  have hfit : Fits sem e'.2.2.1 x'.2.1 := by
    have h := proof_mfr_frel_fits hrel'
    rw [he2] at h
    exact h
  have h := proof_mfr_opq_env hN hO hyp.2.1 hF hl hbs hmv hfit hd
  rw [← he2] at h
  exact h

end

end SSA.V7f394f5c.SC.Pool
