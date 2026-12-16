module

public import Silmaril.SSA.VectorTypicality.Thms
public import Silmaril.SSA.VectorTypicality.Examples.Defs
public import Silmaril.SSA.HeapTypicality.Examples.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
open Silmaril.SSA.AssertionCompleteness HeapTypicality.Examples

private theorem exact_emp : Exact (Assn.emp (I := model N) (Γ := [])) :=
  fun _ => Set.subsingleton_singleton

private theorem alloc_block (k : ℕ) :
    Block .unit k k (realize (model N) (allocate (Γ := Γ) k)) := by
  induction k generalizing Γ with
  | zero => exact .jump .unit
  | succ k ih =>
    have h := Block.op .alloc (Tm.pop (S := sig) (.num 0) .unit) nofun (ih (Γ := .base .loc :: Γ))
    rw [cost, Nat.add_comm 1] at h
    exact h

/-- Exactly the allocations retained in the heap determine the least
arity, even with no names in the return value. -/
theorem Proofs.allocations_iff (k b : ℕ) :
    (∃ Q : Post N [] .unit, Q.Functional ∧ Der (vectorSpecs N) (effects N)
      (.eqReg (.arr .unit .top .one) (realize (model N) (allocate k)) (spec b .emp Q) .emp)) ↔
      k ≤ b := by
  have h := sound (embed (alloc_total k (Assn.emp (I := model N) (Γ := []))))
  have hr := alloc_block (Γ := []) (N := N) k
  rw [normalizable_iff hr exact_emp ((local_iff_typ hr exact_emp.named).mpr h.typ)]
  refine ⟨fun hb => ?_, live_of_le⟩
  obtain ⟨B, u, hx, hc, hd, hs, _⟩ := alloc_run k (N := N) (Γ := []) PUnit.unit emp
  have hl := hb _ _ rfl B _ u hx hd hc.le
  have hsub : B ⊆ supp (𝔸 := N) (PUnit.unit, u) := by
    rw [supp_prod]
    exact (hs.trans (Heap.dom_subset_supp u)).trans Finset.subset_union_right
  rwa [Finset.inter_eq_left.mpr hsub, hc] at hl

theorem Proofs.cells_functional (m n : ℕ) : (cells (N := N) m n).Functional := by
  rintro _ _ x x' _ _ ⟨y, rfl, h⟩ ⟨y', he, h'⟩
  obtain ⟨rfl, hh⟩ := List.cons.inj he
  obtain rfl := (List.cons.inj hh).1
  rw [join_func h h']

private theorem cells_intro {m n : ℕ} {x y : N} {u : Heap N}
    (h : Join (Heap.single x (.num m)) (Heap.single y (.num n)) u) :
    u ∈ ((cells m n).hidden 2).sat (PUnit.unit, x) := by
  have ne : x ≠ y := by simpa using (Heap.join_iff.mp h).1
  refine ⟨[x, y], ⟨rfl, by simp [ne], ?_⟩, y, rfl, h⟩
  rw [supp_punit]
  exact Finset.disjoint_empty_right _

private theorem two_block (m n : ℕ) (b : Bool) :
    Block (.base .loc) 2 2 (realize (model N) (two m n b)) :=
  .op .alloc _ nofun (.op (n := 0) .alloc _ nofun (.jump _))

private theorem two_post (m n : ℕ) (b : Bool) :
    LocalPost 2 (realize (model N) (two m n b)) .emp
      ((if b then cells n m else cells m n).hidden 2) := by
  let U : Assn (model N) [.base .loc] := (if b then cells n m else cells m n).hidden 2
  let v : Tm sig .pure [] (.base .val) := .pop (S := sig) (.num m) .unit
  let w : Tm sig .pure [.base .loc] (.base .val) := .pop (S := sig) (.num n) .unit
  let F : Assn (model N) [.base .loc] := ((specs N).sp SEOp.alloc).postAt v .unit
  have ht : Der (specs N) (effects N) (.reg .part (.arr (.base SBase.loc : sig.Ty) U .one)
      (realize (model N) (two m n b)) .emp (Fx.detNb.both (Fx.detNb.both Fx.one))) := by
    refine .conseq (.op (𝓔 := effects N) (f := SEOp.alloc) (F := .emp) (ε := Fx.detNb.both Fx.one)
      v .unit ?_) (fun _ _ hw => ⟨emp, _, rfl, hw, join_comm (join_emp _)⟩)
    change Der _ _ (.reg _ _ _ (F.star .emp) _)
    rw [star_emp]
    refine .conseq (.op (𝓔 := effects N) (f := SEOp.alloc) (F := F) (ε := Fx.one)
      w .unit ?_) (fun _ _ hw => ⟨emp, _, rfl, hw, join_comm (join_emp _)⟩)
    refine .conseq (.app .stoup _ (Fx.one_le _)) ?_
    rintro ⟨⟨γ, x⟩, y⟩ u ⟨p, q, hp, hq, hj⟩
    change p = Heap.single y ((model N).val (Γ := [.base .loc]) w (γ, x)) at hp
    change q = Heap.single x ((model N).val (Γ := []) v γ) at hq
    simp only [v, w, Model.val] at hp hq
    rw [hp, hq] at hj
    change u ∈ U.sat (γ, (model N).val (Γ := [.base .loc, .base .loc])
      (if b then .var .z else .var (.s .z)) ((γ, x), y))
    cases b
    · simpa only [U, Bool.false_eq_true, ↓reduceIte, Model.val, Model.var] using cells_intro (join_comm hj)
    · simpa only [U, ↓reduceIte, Model.val, Model.var] using cells_intro hj
  exact (local_iff_typ (two_block m n b) exact_emp.named).mpr (sound (embed ht)).typ

/-- Reorder two retained allocations while returning a pointer to
the same logical cell. The two contents need not be equal. -/
theorem Proofs.swap_allocations (m n : ℕ) (φ : Fx) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr (.base SBase.loc : sig.Ty) ((cells m n).hidden 2) φ)
      (realize (model N) (two m n false)) (realize (model N) (two n m true)) .emp) := by
  have hq := Proofs.cells_functional (N := N) m n
  have he : ((cells (N := N) m n).hidden 2).Entails ((cells m n).hidden 2) := fun _ _ h => h
  exact .transReg (normalize_to (two_block m n false) exact_emp hq (two_post m n false) he φ)
    (.symmReg (normalize_to (two_block n m true) exact_emp hq (two_post n m true) he φ))

/-- Two live names can be exchanged inside the same restriction. -/
theorem Proofs.fixed_vector_not_injective {x y : N} (h : x ≠ y) :
    Res.mk {x, y} (x, y) = Res.mk {x, y} (y, x) ∧ (x, y) ≠ (y, x) := by
  refine ⟨Res.mk_eq_mk.mpr ⟨FinPerm.swap x y, ?_, ?_⟩, fun he => h (congrArg Prod.fst he)⟩
  · change (FinPerm.swap x y x, FinPerm.swap x y y) = (y, x)
    rw [FinPerm.swap_apply_left, FinPerm.swap_apply_right]
  · intro z hz
    rw [supp_prod, supp_name, supp_name] at hz
    simp only [Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [FinPerm.swap_apply_left, FinPerm.swap_apply_right]

end SSA.VectorTypicality
