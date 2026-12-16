module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples

/-! # Successful and failing release/acquire contracts -/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

/-- The two inputs have distinct exit tags. -/
theorem choose_den (γ : (Std.model A).env inputs) :
    (choose.tr.emb (Std.thr A)).den γ = match γ.2 with
      | .inl _ => Tree.ret (.inr PUnit.unit)
      | .inr _ => Tree.ret (.inl (.inr PUnit.unit)) :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples.choose_den A γ

theorem choose_valid :
    (Native.room (Concurrent.regions (.safety .tot)) (Concurrent.lexical (Std.thr A) inputs exits)).Entails ∅
      (Native.contract (obsA (Std.thr A) inputs ⊤ ∅).sat choose (returns A inputs).at) :=
  (Concurrent.lexical_iff ..).mpr (Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples.choose_valid A)

/-- The source name, both exits and both inputs survive the lowering. -/
theorem choose_total (γ : (Std.model A).env inputs) :
    Compiled (fun r : Rgn Std.sig inputs exits => (r.tr.emb (Std.thr A)).den γ)
      .tot ∅ choose {emp} (Machine.plus (postD (returns A inputs) γ (Obs.obs ⊤ ∅))) := by
  open Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples in
    simpa only [input_support A γ, empty_entry] using
      compiled_region _ choose (choose_valid A) γ (fun _ => discharged A γ)

/-- This includes memories with prior history. -/
theorem detached :
    Runs .tot ∅ ((Dynamic.program A).den PUnit.unit) {emp}
      (Machine.plus (exitPostT (Assn.emp : CAssn (Std.thr A) [.unit]))) := by
  rw [← Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples.empty_entry A (Γ := []) PUnit.unit]
  apply closed_total (U := obsA (Std.thr A) [] ⊤ ∅) (φ := Fx.one)
  rw [Std.star_emp]; exact Dynamic.program_total A

theorem detached_completion (root : A) (g : Heap A) :
    ∀ B d, Run root (start root ((Dynamic.program A).den PUnit.unit) g) B d →
      ∃ B' x e, Exits root d B' x e :=
  ((detached A).initial root rfl (join_comm (join_emp g))).completion

/-- Neel Krishnaswami's program with allocation, two fractional owners
and a join, also on non-initial memories. -/
theorem protected_total :
    Runs .tot ∅ ((Std.prog2 (𝔸 := A)).den PUnit.unit) {emp} (Machine.plus (exitPostT Std.post2)) := by
  simpa only [Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples.empty_entry] using
    closed_total (Dynamic.protected_valid A .tot).1

/-- Countermodel at a well-formed singleton heap. No exit predicate
can make this term safe. -/
theorem use_after_free (x : A) (v : Val A) (Q : Set (Val A × Heap A)) :
    ¬ Runs .part {x} ((useAfterFree (A := A)).den (PUnit.unit, x)) {Heap.single x v} Q :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.Examples.reject A x v Q

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples
