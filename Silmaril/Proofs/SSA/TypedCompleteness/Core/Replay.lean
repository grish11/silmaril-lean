module

public import Silmaril.Proofs.SSA.TypedCompleteness.Core.Safety

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Core.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


variable {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {γ : (model N).env Γ} {w u : Heap N}

theorem part {h g : Heap N} (hj : Join h g w) : supp (𝔸 := N) h ⊆ supp w := by
  rw [Heap.w1 h g w hj]
  exact Finset.subset_union_left

private theorem atom (hf : f ≠ .ch) (E : Finset N)
    (hs : ¬ (model N).M.Faults ((model N).act f ((model N).val v γ)) w) :
    ∃ (D B : Finset N) (b : (model N).ty (sig.etrg f)) (u : Heap N),
      D.card ≤ 1 ∧ B.card ≤ cost f ∧ Disjoint B (E ∪ supp γ) ∧
      ∀ h g, Join h g w → Disjoint D g.dom →
        ∃ q, (model N).M.Exits ((model N).act f ((model N).val v γ)) h B b q ∧ Join q g u := by
  by_cases ha : f = .alloc
  · subst f
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ (E ∪ supp γ))
    have hw := fun h => hx (Finset.mem_union_left _ h)
    have he := fun h => hx (Finset.mem_union_right _ h)
    refine ⟨∅, {x}, x, w.set x ((model N).val v γ), by simp, by simp [cost],
      Finset.disjoint_singleton_left.mpr he, ?_⟩
    intro h g hj _
    exact ⟨_, alloc v (fun h => hw (part hj h)) (fun h => he (Finset.mem_union_right _ h)),
      Heap.join_set hj (fun h => hw (part (join_comm hj) (Heap.dom_subset_supp g h))) _⟩
  obtain ⟨D, b, u, hb, h⟩ := Existing.Proofs.covered_act ⟨hf, ha⟩ w hs
  exact ⟨D, ∅, b, u, hb, Nat.zero_le _, Finset.disjoint_empty_left _, h⟩

variable {r : R N Γ A} {d n : ℕ} {D B : Finset N} {a : (model N).ty A}

theorem whole (h : Replays r γ w D B a u) : (model N).M.Exits (r.den γ) w B a u := by
  obtain ⟨_, q, hx, hj⟩ := h w emp (join_emp w) (Finset.disjoint_empty_right D)
  rwa [join_func hj (join_emp q)]

theorem replay (hr : Block A d n r) (γ : (model N).env Γ) (w : Heap N) (E : Finset N)
    (hs : ¬ (model N).M.Faults (r.den γ) w) :
    ∃ D B a u, D.card ≤ d ∧ B.card ≤ n ∧ Disjoint B E ∧ Replays r γ w D B a u := by
  induction hr generalizing w with
  | jump v =>
    exact ⟨∅, ∅, _, w, Nat.zero_le _, Nat.zero_le _, Finset.disjoint_empty_left _,
      fun h _ hj _ => ⟨(model N).M.not_faults_ret, h, .ret _ _, hj⟩⟩
  | abort v => exact ((model N).val v γ).elim
  | let_ v _ ih =>
    obtain ⟨D, B, a, u, hd, h⟩ := ih (γ, (model N).val v γ) w hs
    exact ⟨D, B, a, u, Nat.le_succ_of_le hd, h⟩
  | letpair v _ ih =>
    obtain ⟨D, B, a, u, hd, h⟩ := ih ((γ, ((model N).val v γ).1), ((model N).val v γ).2) w hs
    exact ⟨D, B, a, u, Nat.le_succ_of_le hd, h⟩
  | case v _ _ ih jh =>
    simp only [Replays, RTm.den] at hs ⊢
    cases e : (model N).val v γ <;> rw [e] at hs
    · obtain ⟨D, B, a, u, hd, h⟩ := ih _ w hs
      exact ⟨D, B, a, u, Nat.le_succ_of_le hd, h⟩
    · obtain ⟨D, B, a, u, hd, h⟩ := jh _ w hs
      exact ⟨D, B, a, u, Nat.le_succ_of_le hd, h⟩
  | @op Γ d n f r v hf _ ih =>
    have hc := funSupports_cont r γ id (fun _ _ => rfl)
    have hn := Machine.not_faults_of_bind (Machine.withGhost_equivariant equivariant) hc hs
    obtain ⟨D, B, b, q, hD, hB, hb, hd⟩ := atom hf E hn
    obtain ⟨hb, hg⟩ := Finset.disjoint_union_right.mp hb
    obtain ⟨_, hx, hj⟩ := hd w emp (join_emp w) (Finset.disjoint_empty_right D)
    obtain rfl := join_func hj (join_emp _)
    obtain ⟨F, C, a, u, hF, hC, hc', he⟩ := ih (γ, b) _ (Machine.not_faults_cont hc hs hx hg)
    refine ⟨F ∪ D, B ∪ C, a, u, (Finset.card_union_le _ _).trans (Nat.add_le_add hF hD),
      (Finset.card_union_le _ _).trans (Nat.add_le_add hB hC), Finset.disjoint_union_left.mpr ⟨hb, hc'⟩, ?_⟩
    intro h g hj hd'
    obtain ⟨h₁, h₂⟩ := Finset.disjoint_union_left.mp hd'
    obtain ⟨_, hx, hj'⟩ := hd h g hj h₂
    obtain ⟨ht, _, hy, hj''⟩ := he _ g hj' h₁
    exact ⟨safe_op hf hx hg ht, _, hx.bind hc hg hy, hj''⟩

end SSA.TypedCompleteness.Core.Proofs
