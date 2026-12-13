module

import Silmaril.Machine.PwTTrace.Thms
import Silmaril.Semantics.PwT.Examples.Thms

/-! Client checks of the distinction between support entries, occurrences and labels. -/

namespace Silmaril.Machine.PwTTrace

open Semantics.PwT

variable (α : ThreadId) (x : Loc) (v : Value)

private def put : Action := ⟨.store .plain .relaxed x v, α⟩

private theorem literal_schedule (es : List Event) (n : Nat) (xs : List Action)
    (h : ∀ e, e ∈ es ↔ e < n) :
    Schedule (literalWrites es α x v) xs ↔ xs = List.replicate n (put α x v) := by
  apply schedule_chain_iff
  · simpa [literalWrites, Model.ofNamed] using h
  · intro j
    have hit := (h j.val).mpr (by simpa using j.isLt)
    rw [List.get_eq_getElem, List.getElem_replicate]
    simp [literalWrites, ofNamed_label, hit, put]
  · intro j k
    have hj := (h j.val).mpr (by simpa using j.isLt)
    have hk := (h k.val).mpr (by simpa using k.isLt)
    simp [literalWrites, ofNamed_dep, hj, hk]

-- A duplicated support entry cannot produce two copies.
example : ¬ Schedule (literalWrites [0, 0] α x v) [put α x v, put α x v] := by
  rw [literal_schedule α x v [0, 0] 1 _ (by simp)]
  simp

-- Both the coalesced and the two-occurrence observations of §4.4 survive.
example :
    let w := Stmt.write x .relaxed (.val v)
    let a := put α x v
    StmtObserves α (.seq w w) (fun l => [l]) [a] ∧
    StmtObserves α (.seq w w) (fun l => [l]) [a, a] := by
  have single := literal_schedule α x v [0] 1 [put α x v] (by simp)
  have pair := literal_schedule α x v [0, 1] 2 [put α x v, put α x v]
    (by change ∀ e : Nat, e ∈ [0, 1] ↔ e < 2; intro e; simp; omega)
  have complete := fun es => literal_complete es α x v
  exact ⟨⟨_, repeated_store_coalesces 0 α x v, (complete _).wf, joint_of_complete (complete _),
            _, single.mpr rfl, rfl⟩,
         ⟨_, (repeated_store_separates α x v).1, (complete _).wf, joint_of_complete (complete _),
            _, pair.mpr rfl, rfl⟩⟩

-- Even when every event is hidden, false termination excludes the output.
example : ¬ Observes (Model.localInit []) (fun _ => ([] : List Action)) [] := by
  rintro ⟨_, ⟨w, _, term, _⟩, _⟩
  exact holds_ff w term

end Silmaril.Machine.PwTTrace
