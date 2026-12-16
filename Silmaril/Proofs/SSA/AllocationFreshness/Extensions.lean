module

public import Silmaril.SSA.AllocationFreshness.Thms
public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms
public import Silmaril.SSA.HeapTypicality.Thms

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

/-- The right-hand term is exactly the existing real dispatcher
applied to the left-hand block. -/
theorem Proofs.indirect_route :
    realize (model N) (indirect (Γ := Γ)) =
      FootprintCompleteness.route (.arr (.base .loc)) (realize (model N) direct) := by
  rfl

omit [Infinite N] in
/-- Each cell contributes at most one pointer target. -/
theorem Proofs.dangling_le_size (w : Heap N) : (w.rng \ w.dom).card ≤ w.dom.card := by
  let f : N → N := fun a => match w.val a with
    | some (.name b) => b
    | _ => a
  refine (Finset.card_le_card (t := w.dom.image f) ?_).trans Finset.card_image_le
  intro b hb
  obtain ⟨a, ha⟩ := Heap.mem_rng.mp (Finset.mem_sdiff.mp hb).1
  exact Finset.mem_image.mpr ⟨a, (w.hdom a).mpr (by rw [ha]; exact Option.some_ne_none _), by simp [f, ha]⟩

/-- This same equation has an original derivation at *every* size
bound. The unrestricted judgement has no such derivation. -/
theorem Proofs.every_size (k : ℕ) :
    Der (specs N) (effects N) (.eqReg (.arr _ (unreferenced (N := N) (Γ := [])) .one)
      (realize (model N) direct) (realize (model N) indirect) (FootprintCompleteness.small k .top)) := by
  exact (unreferenced_derivable_iff _ _).mpr ⟨k, fun _ w hw => (Proofs.dangling_le_size w).trans hw.2⟩

/-- Vector replacement has stoup-let and exhale endpoints even
after an arbitrary substitution. -/
theorem Proofs.vector_entries : BoundedEntries (VectorTypicality.vectorSpecs N) := by
  intro Γ Δ l L t u P h σ
  cases h
  constructor <;> intro v r e <;> cases e

/-- The additional replacement rule preserves the allocation bound. -/
theorem Proofs.vector {E : EffAlg (model N)} {j : Judg (model N) E}
    (h : Der (VectorTypicality.vectorSpecs N) E j) : Invariant j := by
  exact invariant (sg := VectorTypicality.vectorSpecs N) rfl specs_valid
    (fun _ _ _ _ e => VectorTypicality.instance_valid e) Proofs.vector_entries h

/-- The same sharp derivability test holds for this program pair
in the extended vector calculus. -/
theorem Proofs.vector_iff :
    Der (VectorTypicality.vectorSpecs N) (effects N) (.eqReg (.arr _ U φ)
      (realize (model N) direct) (realize (model N) indirect) P) ↔ Uniform P U := by
  exact ⟨fun h => direct_uniform (Proofs.vector h).1, fun h => VectorTypicality.embed (derivable_iff.mpr h)⟩

/-- Adding vector replacement does not establish unrestricted C2. -/
theorem Proofs.not_vector_C2 (E : EffAlg (model N)) : ¬ C2 (VectorTypicality.vectorSpecs N) E := by
  intro h
  have d := h _ _ _ _ syntax_pair.1 syntax_pair.2.1 (counterexample E).1
  exact not_uniform (Γ := []) .unit (direct_uniform (Proofs.vector d).1)

/-- Typicality transfers this equation to every specified implementation
with the fixed data, finite heaps and singleton points-to. -/
theorem Proofs.class_valid (I : HeapTypicality.Class N) :
    (HeapTypicality.language N).Valid I (LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one)
      direct indirect Assn.top := by
  exact HeapTypicality.typical (N := N) (LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one)
    direct indirect Assn.top (counterexample (effects N)).1 I

/-- C1 for this particular fixed heap class and its semantic assertion
language also fails. No larger class of models is quantified here. -/
theorem Proofs.not_fixed_C1 (E : EffAlg (model N)) :
    ¬ (HeapTypicality.language N).C1 (HeapTypicality.distinguished N) (specs N) E := by
  intro h
  exact (counterexample E).2 (h _ _ _ _ Proofs.class_valid)

/-- The unrestricted input has a basis of size zero. The obstruction
to the earlier frame theorem is the lack of upward closure of the post. -/
theorem Proofs.basis_and_post :
    FootprintCompleteness.Based 0 (.top : Assn (model N) []) ∧
      ¬ FootprintCompleteness.Upward (unreferenced (Γ := []) (N := N)) := by
  refine ⟨fun _ w _ => ⟨emp, w, ⟨trivial, le_rfl⟩, trivial, join_comm (join_emp w)⟩, ?_⟩
  intro hu
  obtain ⟨x⟩ := Infinite.nonempty N
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({x} : Finset N)
  let w := Heap.single x (.num 0)
  have he : w ∈ (unreferenced (N := N) (Γ := [])).sat (.unit, x) := by
    apply (unreferenced_iff (Γ := []) .unit x w).mpr
    rw [Heap.mem_rng]
    rintro ⟨a, ha⟩
    simp only [w, Heap.single_val] at ha
    split at ha <;> cases ha
  have hj := Heap.join_single (h := w) (l := y) (by simpa [w] using hy) (.name x)
  have h := hu (.unit, x) (show w.set y (.name x) ∈ _ from ⟨w, _, he, trivial, hj⟩)
  exact (unreferenced_iff (Γ := []) .unit x _).mp h (Heap.mem_rng.mpr ⟨y, by simp [Heap.set_val]⟩)

end SSA.AllocationFreshness
