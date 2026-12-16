module

public import Silmaril.SSA.LocalDivergence.Critical.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Choose
import Silmaril.Proofs.SSA.LocalDivergence.Rename
import Silmaril.Proofs.SSA.LocalDivergence.Instruction

/-! One unframed instruction must escape every finite collection of nominal outcomes. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable (H : UnifHyp M sem J J' sd c c' τ) {ρ : Cfg A S W F (X ⊕ Z)}
  {n m : ℕ}

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] [Nominal A Z] in
private theorem lower (hmn : m ≤ n) (h : LateCut M sem E c' D ρ q n) :
    LateCut M sem E c' D ρ q m := by
  obtain ⟨v, hr, hd⟩ := h
  exact ⟨v, hr.mono (fun _ _ ⟨i, hi, he⟩ => ⟨i, hmn.trans hi, he⟩) (fun _ _ h => h), hd⟩

include H in
private theorem transport (hsd : sd ⊆ D) (hk : Known E D σ q)
    {π : FinPerm A} (fix : ∀ a ∈ D, π a = a) {K : Finset A}
    (h : LateCut M sem E c' K ρ q n) :
    LateCut M sem E c' (K.map π.toEmbedding) (π • ρ) q n := by
  obtain ⟨v, hr, hd⟩ := h
  have hv := (sys_smul H.hE H.hsem hk.env fix).div rfl hd
  unfold stSmul at hv
  rw [hk.state π fix] at hv
  exact ⟨_, perm_cuts H.hcs' π (fun i hi => fix i (hsd hi)) hr, hv⟩

include H in
private theorem actor (hsd : sd ⊆ D) (h : Critical M sem E J' c' t D ρ σ q) :
    ∃ s k v κ p, ρ.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) ∧
      ∀ n, ∃ B N u, Step M sem ρ (E.part q) s B N u ∧ Disjoint B D ∧
        LateCut M sem E c' (D ∪ N) u q n := by
  let P s n := ∃ B N u, Step M sem ρ (E.part q) s B N u ∧ Disjoint B D ∧
    LateCut M sem E c' (D ∪ N) u q n
  have hf := h.known.env.supp_part subset_rfl h.known.state
  have hm : ∀ s m n, m ≤ n → P s n → P s m := by
    rintro _ _ _ he ⟨B, N, u, ht, hd, hv⟩
    exact ⟨B, N, u, ht, hd, lower he hv⟩
  have avail : ∀ n, ∃ s ∈ ρ.pool.dom, P s n := by
    intro n
    obtain ⟨s, B, N, u, v, ht, hd, hr, hv⟩ := raw_next
      (show Family M sem E J' c' t D ρ σ q from ⟨h.good, h.supported, h.bound, h.cuts⟩)
      (fun hb => h.fails (.of_bot hb)) h.exposed hf n
    exact ⟨s, ht.mem_pool, B, N, u, ht, hd, v, hr, hv⟩
  obtain ⟨s, hs, hall⟩ := all_at_one hm avail
  by_cases he : ∃ k v κ p, ρ.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p)
  · obtain ⟨k, v, κ, p, ht⟩ := he
    exact ⟨s, k, v, κ, p, ht, hall⟩
  push Not at he
  obtain ⟨_, hg⟩ := h.good.fits
  have ht : s ∈ D := FMap.dom_subset_of_supports
    (fun π fix => congrArg Cfg.pool (h.supported π fix)) hs
  obtain ⟨_, _, _, hk, hd, _⟩ := hall 0
  obtain ⟨n, bad⟩ := h.bounded _ _ _ _ hk hd
  obtain ⟨_, _, _, hk', hd', hv⟩ := hall n
  obtain ⟨π, fix, _, hN, hu⟩ := structural_orbit H.hE H.hsem hg.good h.supported hf ht he hk' hk hd' hd
  have hh := transport H hsd h.known fix hv
  rw [Finset.map_union, FinPerm.map_eq_of_fixes fix, hN, hu] at hh
  exact (bad hh).elim

include H in
theorem critical_choices (hsd : sd ⊆ D) (h : Critical M sem E J' c' t D ρ σ q) :
    ∃ (s : A) (k : S.Kind) (v : S.Arg k), ∃ κ p, ∃ (O : Set (Res A (S.Ret k × W))),
      ρ.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p) ∧
      M.step ⟨k, v⟩ p.1 = some O ∧ O.Infinite ∧
      ∀ (f : Finset (Res A (S.Ret k × W))) n,
        ∃ B N, ∃ (b : S.Ret k) (w : W), Res.mk B (b, w) ∈ O ∧ Res.mk B (b, w) ∉ f ∧
          Disjoint B D ∧ D ∪ N = D ∪ supp (b, w) ∧
          Step M sem ρ (E.part q) s B N (ρ.setThr s (κ b) (w, p.2)) ∧
          LateCut M sem E c' (D ∪ N) (ρ.setThr s (κ b) (w, p.2)) q n := by
  classical
  obtain ⟨s, k, v, κ, p, ht, ha⟩ := actor H hsd h
  have hn := ((h.good.safe _ _ _ ht).unfold.base k v κ rfl _ _ (join_emp _)).1
  obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp hn
  let P (o : Res A (S.Ret k × W)) (n : ℕ) :=
    ∃ B N, ∃ (b : S.Ret k) (w : W), Res.mk B (b, w) = o ∧
      Disjoint B D ∧ D ∪ N = D ∪ supp (b, w) ∧
      Step M sem ρ (E.part q) s B N (ρ.setThr s (κ b) (w, p.2)) ∧
      LateCut M sem E c' (D ∪ N) (ρ.setThr s (κ b) (w, p.2)) q n
  have hm : ∀ o m n, m ≤ n → P o n → P o m := by
    rintro _ _ _ he ⟨B, N, b, w, eq, hd, hN, hs, hc⟩
    exact ⟨B, N, b, w, eq, hd, hN, hs, lower he hc⟩
  have avail : ∀ n, ∃ o ∈ O, P o n := by
    intro n
    obtain ⟨B, N, u, hs, hd, hu⟩ := ha n
    obtain ⟨b, w, he, hN, rfl⟩ := base_outcome H.hW (H.hM _) h.supported
      (h.known.env.supp_part subset_rfl h.known.state) ht ho hs hd
    exact ⟨_, he, B, N, b, w, rfl, hd, hN, hs, hu⟩
  have bounded (o) (hh : ∀ n, P o n) : False := by
    obtain ⟨B, N, b, w, eq, hd, hN, hs, _⟩ := hh 0
    obtain ⟨n, bad⟩ := h.bounded _ _ _ _ hs hd
    obtain ⟨B', N', b', w', eq', hd', hN', _, hc⟩ := hh n
    obtain ⟨π, fix, hk, hv⟩ := outcome_orbit h.supported ht (eq'.trans eq.symm) hd' hd
    have he := transport H hsd h.known fix hc
    rw [hN', hk, ← hN, hv] at he
    exact bad he
  have escapes (f : Finset (Res A (S.Ret k × W))) (n : ℕ) : ∃ o ∈ O, o ∉ f ∧ P o n := by
    by_contra! hall
    have hf : ∀ m, ∃ o ∈ f, P o m := by
      intro m
      obtain ⟨o, ho, hv⟩ := avail (max n m)
      have ins : o ∈ f := by
        by_contra no
        exact hall o ho no (hm _ _ _ (le_max_left ..) hv)
      exact ⟨o, ins, hm _ _ _ (le_max_right ..) hv⟩
    obtain ⟨o, _, hh⟩ := all_at_one hm hf
    exact bounded o hh
  refine ⟨s, k, v, κ, p, O, ht, ho, ?_, fun f n => ?_⟩
  · intro hf
    obtain ⟨_, hi, hn, _⟩ := escapes hf.toFinset 0
    exact hn (hf.mem_toFinset.mpr hi)
  obtain ⟨o, hi, hn, B, N, b, w, rfl, rest⟩ := escapes f n
  exact ⟨B, N, b, w, hi, hn, rest⟩

include H in
theorem critical_infinite (hsd : sd ⊆ D) (h : Critical M sem E J' c' t D ρ σ q) :
    ¬ FiniteChoices M σ := by
  intro hf
  obtain ⟨s, k, v, κ, p, O, ht, hm, hi, _⟩ := critical_choices H hsd h
  obtain ⟨u, hu, he⟩ := h.bound.thr ht
  rw [show u = Tree.bind _ _ from he, Tree.bind_node] at hu
  exact hi (hf _ _ _ _ _ hu O hm)

end SSA.LocalDivergence.Proofs
