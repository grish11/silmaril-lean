module

public import Silmaril.SSA.AllocationFreshness.Derivability.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

open HeapTypicality (effects)

variable {P : Assn (model N) Γ} {U : Assn (model N) (.base .loc :: Γ)} {φ : Fx}

/-- A witness for every fresh choice, including above an arbitrary frame. -/
theorem Proofs.direct_exit (γ : (model N).env Γ) (w : Heap N) (x : N)
    (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Exits ((realize (model N) direct).den γ) w {x} x (w.set x (.num 0)) := by
  let v : Tm sig .pure Γ (.base .val) := .pop (S := sig) (.num 0) .unit
  let t : RTm (model N) (.base .loc :: Γ) (.arr (.base .loc)) .reg := .app .stoup (.var .z)
  have he : t.den (γ, x) = Tree.ret x := by simp only [t, RTm.den, Model.val, Model.var]
  have h := alloc_exit v t γ w x he hw hg
  have eq : (model N).val v γ = .num 0 := by simp only [v, Model.val]; rfl
  rw [eq] at h
  exact h

/-- The different real terms have identical computation trees. -/
theorem Proofs.same_tree (γ : (model N).env Γ) :
    (realize (model N) indirect).den γ = (realize (model N) direct).den γ := by
  change Tree.bind _ (fun x => Tree.ret ((model N).val (Γ := .base .loc :: Γ) (.var .z) (γ, x))) = _
  simp only [Model.val, Model.var, Tree.bind_ret]

/-- Except for domain addresses, only dangling pointers and parameters
can fail a valid post. A uniform bound on dangling pointers suffices. -/
theorem Proofs.uniform_of_dangling {k : ℕ}
    (h : ∀ γ w, w ∈ P.sat γ → (w.rng \ w.dom).card ≤ k) : EveryFresh P U → Uniform P U := by
  obtain ⟨j, hj⟩ := context_bound (N := N) Γ
  intro hf
  refine ⟨k + j, fun γ w hw => ⟨(w.rng \ w.dom) ∪ supp γ,
    (Finset.card_union_le _ _).trans (Nat.add_le_add (h γ w hw) (hj γ)), ?_⟩⟩
  intro x hd he
  rw [Finset.mem_union, not_or] at he
  refine hf γ w hw x ?_ he.2
  rw [Heap.supp_eq, Finset.mem_union, not_or]
  exact ⟨hd, fun hr => he.1 (Finset.mem_sdiff.mpr ⟨hr, hd⟩)⟩

/-- Use an equivariant slice, so a derivation for this slice still
covers all external frames simultaneously. -/
private noncomputable def slice (P : Assn (model N) Γ) (k : ℕ) : Assn (model N) Γ where
  sat γ := {w | w ∈ P.sat γ ∧ (supp (𝔸 := N) w).card ≤ k}
  smul_mem π γ w h := ⟨P.smul_mem π γ w h.1, by rw [supp_smul, Finset.card_map]; exact h.2⟩

/-- A sound allocation contract even for unbounded sets of dangling
targets. The semantic typing is total, deterministic and nonblocking. -/
theorem Proofs.total_of_fresh (hf : EveryFresh P U) :
    ValidReg .tot (.arr _ U .one) (realize (model N) direct) P Fx.detNb := by
  have hs (k : ℕ) : Uniform (slice P k) U := by
    refine Proofs.uniform_of_dangling (k := k) ?_ (fun γ w h => hf γ w h.1)
    intro γ w h
    refine (Finset.card_le_card ?_).trans h.2
    rw [Heap.supp_eq]
    exact Finset.sdiff_subset.trans Finset.subset_union_right
  intro γ
  have ok (w : Heap N) :=
    ((Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ e => e.elim)
      (typed (hs (supp (𝔸 := N) w).card))) γ).holds
  refine Machine.holdsL_one_iff.mpr ⟨⟨?_, ?_⟩, fun hr => hr.elim, ?_, ?_⟩
  · exact fun w hw => (ok w).1.1 w ⟨hw, le_rfl⟩
  · exact fun w hw => (ok w).1.2 w ⟨hw, le_rfl⟩
  · exact fun hd w hw => (ok w).2.2.1 hd w ⟨hw, le_rfl⟩
  · exact fun hn w hw => (ok w).2.2.2 hn w ⟨hw, le_rfl⟩

/-- Semantic validity at any exit post checks exactly the fresh addresses.
It includes both safety typings and agreement in every standard frame. -/
theorem Proofs.valid_iff :
    EqReg (.arr _ U φ) (realize (model N) direct) (realize (model N) indirect) P ↔ EveryFresh P U := by
  constructor
  · intro h γ w hp x hw hg
    obtain ⟨q, hj, hq⟩ := (h.1.typ γ).exits ((LTyR.arr _ U φ).supports_post γ)
      hp (join_emp w) (Proofs.direct_exit γ w x hw hg) (by
        rw [NomSepAlg.supp_emp, Finset.empty_union, Finset.disjoint_singleton_left]
        exact hg)
    rw [join_func hj (join_emp q)]
    exact hq
  · intro hf
    have ht : TypReg (.arr _ U φ) (realize (model N) direct) P := (Proofs.total_of_fresh hf).typ
    refine ⟨validReg_none_iff.mpr ht, validReg_none_iff.mpr ?_, ?_⟩
    · intro γ; rw [Proofs.same_tree]; exact ht γ
    · intro γ w hw g p hj; rw [Proofs.same_tree]

end SSA.AllocationFreshness
