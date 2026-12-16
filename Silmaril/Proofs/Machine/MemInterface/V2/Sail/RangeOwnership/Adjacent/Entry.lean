module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Derivation

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (entry)
open _root_.SSA.RAModelBridge

theorem agrees (a : Nat) : SchedulerRA.agrees (bytes a) (heap a) := by
  intro x
  by_cases h : x = a + 1
  · subst x; simp [heap, Heap.set_val, bytes, SchedulerRA.value]
  · by_cases k : x = a <;> simp [heap, Heap.set_val, Heap.single_val, h, k, bytes, SchedulerRA.value]

theorem pre_holds (a : Nat) : heap a ∈ entry (pre.sat (env a)) := by
  let h := Heap.single a (.num 0)
  let j := Heap.single (a + 1) (.num 0)
  have hj : Join h j (heap a) := Heap.join_single (by simp [h]) _
  unfold pre
  rw [cellF_assn, cellF_assn]
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  let _ : SepAlg (Tok Nat (thr Nat).Fml) := (inferInstance : NomSepAlg Nat (Tok Nat (Fml Nat))).toSepAlg
  refine ⟨((h, emp), emp), ((j, emp), Obs.obs ⊤ ∅), ?_, ?_, ⟨⟨hj, join_emp _⟩, join_comm (join_emp _)⟩⟩
  · refine ⟨?_, rfl, rfl⟩
    rw [mem_pt, Std.val_var_z, val_numT]; rfl
  · refine ⟨((j, emp), emp), (emp, Obs.obs ⊤ ∅), ⟨?_, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨join_emp _, join_comm (join_emp _)⟩⟩
    rw [mem_pt, Std.val_var_s, Std.val_var_z, val_numT]; rfl

theorem heap_names (a : Nat) : supp (𝔸 := Nat) (heap a) = {a + 1, a} := by
  apply Finset.Subset.antisymm
  · simpa [heap, Heap.supp_single, SSA.Val.supp_num] using
      Heap.supp_set_subset (Heap.single a (.num 0)) (a + 1) (.num 0)
  · simpa [heap] using Heap.dom_subset_supp (heap a)

theorem certified (a : Nat) : Certified 0 (source a) := by
  let s : Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Start Nat :=
    ⟨0, Memory.initial (heap a), emp⟩
  refine typed_region (s := s) (derived .part).toCDer (pre_holds a)
    ⟨?_, initial_wf _, join_emp _, initial_visible⟩
  change supp (𝔸 := Nat) (env a) ⊆ insert 0 (supp (heap a))
  rw [heap_names]
  unfold env inputs
  erw [supp_prod, supp_prod, supp_name, supp_name]
  have nil : supp (𝔸 := Nat) PUnit.unit ⊆ (∅ : Finset Nat) :=
    supp_subset (fun _ _ => Subsingleton.elim _ _)
  rw [Finset.subset_empty.mp nil]
  simp

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
