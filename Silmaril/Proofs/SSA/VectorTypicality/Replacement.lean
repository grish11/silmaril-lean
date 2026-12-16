module

public import Silmaril.SSA.VectorTypicality.Semantics.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

variable {P : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}

/-- The witness and its heap mention only the parameters of a functional post. -/
theorem Proofs.support {Q : Post N Γ A} (hq : Q.Functional)
    {γ : (model N).env Γ} {ys : List N} {a : (model N).ty A} {u : Heap N}
    (hu : u ∈ Q.sat γ ys a) : supp (a, u) ⊆ supp γ ∪ ys.toFinset := by
  refine supp_subset fun π hf => ?_
  have eg : π • γ = γ := smul_eq_of_fixes_supp fun b h => hf b (Finset.mem_union_left _ h)
  have ey : ys.map π = ys := by
    conv_rhs => rw [← List.map_id ys]
    exact List.map_congr_left fun b hb => hf b (Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
  have h := Q.perm π γ ys a u hu
  rw [eg, ey] at h
  exact hq _ _ _ _ _ _ h hu

/-- Dead parameters may clash with an external frame. Move just those,
fixing the environment, the result and its owned heap. -/
private theorem avoid {γ : (model N).env Γ} {B : Finset N} {a : (model N).ty A}
    {u g : Heap N} (hB : Disjoint B (supp g)) (hs : supp (a, u) ⊆ supp γ ∪ B)
    (h : u ∈ (Q.hidden n).sat (γ, a)) :
    ∃ zs, Fresh n zs (supp γ ∪ supp g) ∧ u ∈ Q.sat γ zs a := by
  obtain ⟨ys, hy, hu⟩ := h
  let D := supp (𝔸 := N) γ ∪ supp (𝔸 := N) (a, u)
  obtain ⟨π, hf, hd⟩ := exists_fresh_perm (ys.toFinset \ D) D (supp γ ∪ supp g)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
  have eg : π • γ = γ := smul_eq_of_fixes_supp fun b hb => hf b (Finset.mem_union_left _ hb)
  have eu : π • (a, u) = (a, u) :=
    smul_eq_of_fixes_supp fun b hb => hf b (Finset.mem_union_right _ hb)
  refine ⟨ys.map π, ⟨by simpa using hy.1, hy.2.1.map π.injective, ?_⟩, ?_⟩
  · rw [names_map, Finset.disjoint_left]
    rintro _ hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hm
    by_cases hh : b ∈ D
    · change π b ∉ supp γ ∪ supp g
      rw [hf b hh, Finset.mem_union, not_or]
      have hn := Finset.disjoint_left.mp hy.2.2 hb
      have hbu := (Finset.mem_union.mp hh).resolve_left hn
      exact ⟨hn, Finset.disjoint_left.mp hB ((Finset.mem_union.mp (hs hbu)).resolve_left hn)⟩
    · exact Finset.disjoint_left.mp hd (Finset.mem_map.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hh⟩, rfl⟩)
  · have h' := Q.perm π γ ys a u hu
    have ha : π • a = a := congrArg Prod.fst eu
    have hv : π • u = u := congrArg Prod.snd eu
    rwa [eg, ha, hv] at h'

/-- Vector replacement on every framed input, including divergence.
The code need only be total and nonblocking with the hidden post. -/
theorem Proofs.replace {P : Assn (model N) Γ} {Q : Post N Γ A} {n : ℕ}
    {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx}
    (hp : Exact P) (hq : Q.Functional)
    (hc : ValidReg .tot (.arr A (Q.hidden n) .one) c P ε) (hnb : ε.nb) :
    AgreeReg c (spec n P Q) P := by
  intro γ p hw g w hj
  have ht := (hc γ).1
  have hnd := (ht.2 p hw g w hj).1
  obtain ⟨hnf, hex, hsup⟩ := (hc γ).holds.2.2.2 hnb p hw g w hj
  have hpe : supp (𝔸 := N) p ⊆ supp γ := by
    refine supp_subset fun π hπ => hp γ ?_ hw
    have h := P.smul_mem π γ p hw
    rwa [smul_eq_of_fixes_supp hπ] at h
  have claim : ∀ o, (model N).M.ExitsTo (c.den γ) w o →
      ∃ ys, Fresh n ys (supp γ ∪ supp g) ∧ o ∈ Q.outcomes γ ys g := by
    rintro _ ⟨_, _, _, hx, rfl⟩
    obtain ⟨B, a, v, he, eq, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant equivariant)
      (supp γ ∪ supp p ∪ supp g)
    have hb := hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    have hg := hd.mono_right Finset.subset_union_right
    obtain ⟨u, ju, hu⟩ := ht.1.exits ((LTyR.arr A (Q.hidden n) .one).supports_post γ)
      hw hj he (Finset.disjoint_union_right.mpr ⟨hg, hb⟩)
    obtain ⟨u', ju', hs⟩ := hsup B a v he hd
    rw [join_cancel ju' ju, Finset.union_eq_left.mpr hpe] at hs
    obtain ⟨ys, hy, hqv⟩ := avoid hg hs hu
    refine ⟨ys, hy, a, u, v, hqv, ju, eq.trans (Res.mk_congr ?_)⟩
    have hf := Proofs.support hq hqv
    obtain ⟨hyγ, hyg⟩ := Finset.disjoint_union_right.mp hy.2.2
    intro b hm
    rw [supp_prod, Heap.w1 _ _ _ ju, ← Finset.union_assoc, ← supp_prod] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ⟨fun h => (Finset.mem_union.mp (hf hm)).resolve_left (Finset.disjoint_left.mp hb h),
        fun h => (Finset.mem_union.mp (hs hm)).resolve_left (Finset.disjoint_left.mp hyγ h)⟩
    · exact iff_of_false (Finset.disjoint_right.mp hg hm) (Finset.disjoint_right.mp hyg hm)
  obtain ⟨o, ho⟩ := hex.resolve_left hnd
  obtain ⟨ys, hy, hv⟩ := claim o ho
  have hr := spec_out hp hq hw hj hy
  refine Machine.out_eq_of_exits hnf hr.1 hnd hr.2.1 fun z => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨zs, hz, hu⟩ := claim z h
    exact ((spec_out hp hq hw hj hz).2.2 z).mpr hu
  · obtain ⟨a, u, v, hu, ju, rfl⟩ := hv
    obtain ⟨b, u', v', hu', ju', rfl⟩ := (hr.2.2 z).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hq _ _ _ _ _ _ hu hu')
    rwa [join_func ju' ju]

/-- Even outside the block fragment, an agreeing code's every exit fits
the arity. Free names and irrelevant binders do not count. -/
theorem Proofs.necessary {P : Assn (model N) Γ} {Q : Post N Γ A} {k : ℕ}
    {r : RTm (model N) Γ (.arr A) .reg} (hp : Exact P) (hq : Q.Functional)
    (ha : AgreeReg r (spec k P Q) P) {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ)
    {B : Finset N} {a : (model N).ty A} {u : Heap N}
    (hx : (model N).M.Exits (r.den γ) w B a u) : (B ∩ supp (a, u)).card ≤ k := by
  obtain ⟨ys, hy, _⟩ := representative (N := N) (B := ∅) (D := supp γ ∪ supp (emp : Heap N))
    (n := k) (a, u) (by simp) (by simp)
  have hs := (spec_out hp hq hw (join_emp w) hy).of_out_eq (ha γ w hw _ _ (join_emp w))
  obtain ⟨_, _, _, _, _, eq⟩ := (hs.2.2 _).mp ⟨B, a, u, hx, rfl⟩
  rw [live_card eq]
  exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp [List.toFinset_card_of_nodup hy.2.1, hy.1])

end SSA.VectorTypicality
