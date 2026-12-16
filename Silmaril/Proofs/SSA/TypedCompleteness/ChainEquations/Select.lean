module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Branch
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

variable {s : R N Γ A}

private theorem val_wk (v : V Γ) (γ : (model N).env Γ) (x : N) :
    (model N).val (v.wk (B := X)) (γ, x) = (model N).val v γ := by
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk]

omit [Infinite N] in
theorem not_empty {x : N} {u : Val N} {p : Heap N} (hj : Join (Heap.single x u) p emp) : False := by
  have e := Heap.join_val hj (single_val_self x u)
  cases e

-- Removing another cell commutes with peeling this one off.
omit [Infinite N] in
private theorem peel {x y : N} {v z : Val N} {p q w : Heap N}
    (hx : Join (Heap.single x v) p w) (hy : Join (Heap.single y z) q w) (hne : x ≠ y) :
    ∃ g, Join (Heap.single x v) g q ∧ Join (Heap.single y z) g p := by
  obtain ⟨hv, _, _, hp⟩ := of_join_single (join_comm hx)
  have hd : x ∈ q.dom := by
    have hd : x ∈ w.dom := (w.hdom _).mpr (by rw [hv]; exact Option.some_ne_none _)
    simpa [Heap.join_dom hy, hne] using hd
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((q.hdom x).mp hd)
  have he : a = v := Option.some.inj ((Heap.join_val (join_comm hy) ha).symm.trans hv)
  subst a
  exact ⟨_, join_comm (join_erase_single ha), hp.symm ▸ join_comm (Heap.join_erase (join_comm hy) hd)⟩

-- Enumerate at most one branch per position of the right-hand
-- sequence. Crucially the finite list is independent of the input.
abbrev Covers (s : R N Γ A) (v : V Γ) (bs : List (Branch s v)) :=
  ∀ γ (x : N) a w p, Produces s γ a w → Join (Heap.single x ((model N).val v γ)) p w →
    ∃ b ∈ bs, b.test γ ∧ Produces b.tail (γ, x) a p

theorem branches (hs : Chain s) (v : V Γ) : ∃ bs, Covers s v bs := by
  refine induction (F := fun Γ s => ∀ v : V Γ, ∃ bs, Covers s v bs) hs ?_ ?_ v
  · intro Γ a v
    refine ⟨[], fun γ x _ _ _ h hj => ?_⟩
    cases h
    exact (not_empty hj).elim
  intro Γ z t ht ih v
  obtain ⟨bs, hb⟩ := ih v.wk
  refine ⟨head ht z v :: bs.map (later ht z v), ?_⟩
  intro γ x a w p hp hx
  cases hp with
  | @alloc _ _ _ _ y _ q _ hfy hp hy =>
    by_cases hxy : x = y
    · subst y
      have he : (model N).val z γ = (model N).val v γ :=
        Option.some.inj ((Heap.join_val hy (single_val_self ..)).symm.trans
          (Heap.join_val hx (single_val_self ..)))
      rw [he] at hy
      have eq := join_cancel (join_comm hy) (join_comm hx)
      exact ⟨head ht z v, List.mem_cons_self, he, eq ▸ hp⟩
    obtain ⟨g, hg, hj⟩ := peel hx hy hxy
    rw [← val_wk v γ y] at hg
    obtain ⟨b, hm, he, hprod⟩ := hb (γ, y) x a q g hp hg
    refine ⟨later ht z v b, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hm, rfl⟩),
      ⟨y, hfy, he⟩, .alloc _ (x := y) ?_ (prod_swap hprod) ?_⟩
    · rw [supp_push, Finset.mem_insert, not_or]
      exact ⟨Ne.symm hxy, hfy⟩
    rwa [val_wk]

end SSA.TypedCompleteness.ChainEquations.Proofs
