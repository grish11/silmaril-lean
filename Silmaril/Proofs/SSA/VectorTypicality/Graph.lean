module

public import Silmaril.SSA.VectorTypicality.Selection.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

variable {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
  {r : RTm (model N) Γ (.arr A) .reg} {k n d : ℕ}

private noncomputable def candidates (k : ℕ) (r : RTm (model N) Γ (.arr A) .reg)
    (P : Assn (model N) Γ) (U : Assn (model N) (A :: Γ)) : Post N Γ A where
  sat γ ys a := {u | Fresh k ys (supp γ) ∧ u ∈ U.sat (γ, a) ∧
    ∃ w ∈ P.sat γ, (model N).M.ExitsTo (r.den γ) w (Res.mk ys.toFinset (a, u))}
  perm π γ ys a u := by
    rintro ⟨hy, hu, w, hw, he⟩
    refine ⟨(map_supp π γ) ▸ fresh_map π hy, U.smul_mem π (γ, a) _ hu, π • w, P.smul_mem π _ _ hw, ?_⟩
    have h := he.smul' (Machine.withGhost_equivariant equivariant) π
    have hd : π • r.den γ = r.den (π • γ) := RTm.den_smul π r γ
    rw [hd, Res.smul_mk, ← names_map] at h
    exact h

/-- A functional subrelation of the block's graph. Its existential
closure covers every relevant exit and entails the requested post. -/
theorem Proofs.graph {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {k n d : ℕ}
    (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) (hb : Live k n r P) :
    ∃ Q : Post N Γ A, Q.Functional ∧ LocalPost n r P (Q.hidden k) ∧
      ∀ γ ys a u, u ∈ Q.sat γ ys a → Fresh k ys (supp γ) ∧ u ∈ U.sat (γ, a) ∧
        ∃ w ∈ P.sat γ, (model N).M.ExitsTo (r.den γ) w (Res.mk ys.toFinset (a, u)) := by
  let R := candidates k r P U
  have hc := (block_total hr hp.named ok).sound equivariant noInvent Heap.w1 w2 specs_valid
    (fun _ _ _ _ h => h.elim)
  have unique : ∀ γ ys zs a b u v, u ∈ R.sat γ ys a → v ∈ R.sat γ zs b →
      Res.mk ys.toFinset (a, u) = Res.mk zs.toFinset (b, v) := by
    rintro γ ys zs a b u v ⟨_, _, w, hw, hx⟩ ⟨_, _, w', hw', hv⟩
    obtain rfl := hp γ hw hw'
    have ht : (model N).M.Det (r.den γ) (P.sat γ) := ((hc γ).2 .det trivial).1
    rcases (ht w hw _ _ (join_emp w)).2 with ⟨_, hn⟩ | ⟨_, _, _, he⟩
    · exact (hn _ hx).elim
    · exact (he _ hx).trans (he _ hv).symm
  have supp_le : ∀ γ ys a u, u ∈ R.sat γ ys a → supp (a, u) ⊆ supp γ ∪ ys.toFinset := by
    intro γ ys a u hu
    have hs : supp (𝔸 := N) (Res.mk ys.toFinset (a, u)) ⊆ supp γ := by
      refine supp_subset fun π hπ => ?_
      have h := R.perm π γ ys a u hu
      rw [smul_eq_of_fixes_supp hπ] at h
      rw [Res.smul_mk, ← names_map]
      exact unique _ _ _ _ _ _ _ h hu
    rw [Res.supp_mk] at hs
    intro i hi
    by_cases h : i ∈ ys.toFinset
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (hs (Finset.mem_sdiff.mpr ⟨hi, h⟩))
  obtain ⟨Q, hq, hsub, hon⟩ := select R supp_le
  refine ⟨Q, hq, fun γ w hw => ⟨(ok γ w hw).1, ?_⟩, fun _ _ _ _ h => hsub _ _ _ h⟩
  intro B a u hx hd hcard
  obtain ⟨ys, hy, eq⟩ := representative (a, u) hd (hb γ w hw B a u hx hd hcard)
  have hu : u ∈ R.sat γ ys a := ⟨hy, (ok γ w hw).2 B a u hx hd hcard, w, hw, B, a, u, hx, eq⟩
  obtain ⟨zs, b, v, hv⟩ := hon γ ⟨ys, a, u, hu⟩
  have h := hsub γ zs b hv
  obtain ⟨π, e, hf, _⟩ := Res.exists_perm_of_mk_eq (unique _ _ _ _ _ _ _ h hu) (supp γ) h.1.2.2 hy.2.2
  have h' := (Q.hidden k).smul_mem π (γ, b) v ⟨zs, h.1, hv⟩
  change π • v ∈ (Q.hidden k).sat (π • γ, π • b) at h'
  have eb : π • b = a := congrArg Prod.fst e
  have ev : π • v = u := congrArg Prod.snd e
  rwa [smul_eq_of_fixes_supp hf, eb, ev] at h'

end SSA.VectorTypicality
