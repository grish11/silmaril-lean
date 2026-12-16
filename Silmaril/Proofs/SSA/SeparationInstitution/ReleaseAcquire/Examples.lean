module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.ReleaseAcquire
open Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

theorem choose_den (γ : (Std.model A).env inputs) :
    (choose.tr.emb (Std.thr A)).den γ = match γ.2 with
      | .inl _ => Tree.ret (.inr PUnit.unit)
      | .inr _ => Tree.ret (.inl (.inr PUnit.unit)) := by
  have e : (choose.tr.emb (Std.thr A)) = .case (.var .z) (.app (.snd .stoup) .unit)
      (.app (.snd (.fst .stoup)) .unit) := by
    simp only [choose, Rgn.tr, Tm.C, Tm.Cren, LTm.subst₁, LTm.subst, LTm.ren, LTm.proj,
      LTm.emb, Tm.subst, Tm.ren, Subst.cons, Ren.id, Tm.up]
  rw [e, CTm.den, Std.val_var_z]; cases γ.2 <;> rfl

theorem choose_valid :
    Concurrent.Region .tot (returns A inputs) (choose.tr.emb (Std.thr A))
      (obsA (Std.thr A) inputs ⊤ ∅) := by
  apply Concurrent.region_tot.mpr
  apply CValidRegT.case
  · refine CValidRegT.conseq ?_ (Std.and_entails_left _ _)
    exact CValidRegT.app (CValidLabT.stoup (returns A _)).snd .unit
  · refine CValidRegT.conseq ?_ (Std.and_entails_left _ _)
    exact CValidRegT.app (CValidLabT.stoup (returns A _)).fst.snd .unit

theorem discharged (γ : (Std.model A).env inputs) : Discharged (returns A inputs) γ := by
  rintro ((x | x) | x) p O h
  · cases x
  · exact (Obs.obs.inj h.2).2
  · exact (Obs.obs.inj h.2).2

theorem input_support (γ : (Std.model A).env inputs) : supp (𝔸 := A) γ = ∅ := by
  apply Finset.subset_empty.mp
  apply supp_subset
  intro π _
  rcases γ with ⟨_, _ | _⟩ <;> rfl

theorem empty_entry {Γ : Ctx Std.sig} (γ : (Std.model A).env Γ) :
    entry ((obsA (Std.thr A) Γ ⊤ ∅).sat γ) = {emp} := by
  ext h
  exact ⟨fun hp => congrArg Prod.fst hp.1, fun e => e ▸ ⟨rfl, rfl⟩⟩

theorem reject (x : A) (v : Val A) (Q : Set (Val A × Heap A)) :
    ¬ Runs .part {x} ((useAfterFree (A := A)).den (PUnit.unit, x)) {Heap.single x v} Q := by
  intro hr
  let h := Heap.single x v
  have ha : (Start.mk x (Memory.initial h) emp).admits {x} h :=
    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), initial_wf h, join_emp h, initial_visible⟩
  have hc := runs_iff.mp hr _ h rfl ha
  obtain ⟨d, hs, hf, _⟩ := use_after_free_fault x x v
  exact hc.safe ⟨_, d, .step hs (.refl d), hf⟩

end Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples
