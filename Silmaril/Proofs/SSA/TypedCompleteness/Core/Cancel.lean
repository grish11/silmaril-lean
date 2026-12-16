module

public import Silmaril.Proofs.SSA.TypedCompleteness.Core.Replay

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Core.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


variable {X : Type} [Nominal N X] {a b : X} {q q' u u' g : Heap N} {B C : Finset N}

-- The comparison permutation must fix the entire frame support.
-- Disjointness from the frame domain alone would omit dangling pointers.
theorem cancel (hj : Join q g u) (hj' : Join q' g u')
    (hb : Disjoint B (supp g)) (hc : Disjoint C (supp g))
    (eq : Res.mk B (a, u) = Res.mk C (b, u')) : Res.mk B (a, q) = Res.mk C (b, q') := by
  obtain ⟨π, he, fix, free, bound⟩ := Res.exists_perm_of_mk_eq eq (supp g) hb hc
  have eg : π • g = g := smul_eq_of_fixes_supp fix
  have ea : π • a = b := congrArg Prod.fst he
  have eu : π • u = u' := congrArg Prod.snd he
  have h := NomSepAlg.join_smul π hj
  rw [eg, eu] at h
  refine Res.mk_eq_mk.mpr ⟨π, Prod.ext ea (join_cancel h hj'), ?_⟩
  have sub : supp (𝔸 := N) (a, q) ⊆ supp (a, u) := by
    rw [supp_prod, supp_prod]
    exact Finset.union_subset_union (Finset.Subset.refl _) (part hj)
  exact fun x hx => ⟨free x (sub hx), bound x (sub hx)⟩

private def keep (w : Heap N) (p : N → Prop) [DecidablePred p] : Heap N where
  dom := w.dom.filter p
  val x := if p x then w.val x else none
  hdom x := by by_cases hx : p x <;> simp [hx, w.hdom]

omit [Infinite N] in
private theorem split (w : Heap N) (D : Finset N) :
    ∃ h g, Join h g w ∧ h.dom.card ≤ D.card ∧ Disjoint D g.dom := by
  let h := keep w (· ∈ D)
  let g := keep w (· ∉ D)
  have hh : h.dom ⊆ D := fun _ hx => (Finset.mem_filter.mp hx).2
  have hg : Disjoint D g.dom := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2 hx
  refine ⟨h, g, Heap.join_iff.mpr ⟨hg.mono_left hh, ?_⟩, Finset.card_le_card hh, hg⟩
  apply Heap.ext_val
  funext x
  rw [Heap.union_val]
  by_cases hx : x ∈ D <;> simp [h, g, keep, hx]

variable {r s : R N Γ A} {d n e m : ℕ} {γ : (model N).env Γ} {w : Heap N}

theorem shared (hr : Block A d n r) (hs : Block A e m s) (nf : ¬ (model N).M.Faults (r.den γ) w)
    (eq : (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    ∃ h g, Join h g w ∧ h.dom.card ≤ d + e ∧ ¬ (model N).M.Faults (r.den γ) h ∧
      (model N).M.out (r.den γ) h = (model N).M.out (s.den γ) h := by
  obtain ⟨D, B, a, u, hd, _, hb, hx⟩ := replay hr γ w (supp w) nf
  have ho := (single hr nf (whole hx)).of_out_eq eq.symm
  obtain ⟨E, C, b, v, he, _, hc, hy⟩ := replay hs γ w (supp w) ho.1
  have hey : Res.mk C (b, v) = Res.mk B (a, u) := (ho.2.2 _).mp ⟨_, _, _, whole hy, rfl⟩
  obtain ⟨h, g, hj, hm, hg⟩ := split w (D ∪ E)
  obtain ⟨hp, hq⟩ := Finset.disjoint_union_left.mp hg
  obtain ⟨hn, p, hpx, hu⟩ := hx h g hj hp
  obtain ⟨hn', q, hqy, hv⟩ := hy h g hj hq
  have sub := part (join_comm hj)
  have ep := cancel hu hv (hb.mono_right sub) (hc.mono_right sub) hey.symm
  have oz := single hs hn' hqy
  rw [← ep] at oz
  exact ⟨h, g, hj, hm.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hd he)),
    hn, (single hr hn hpx).out_eq oz⟩

end SSA.TypedCompleteness.Core.Proofs
