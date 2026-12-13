module

import Silmaril.Semantics.PwT.Examples.Thms

/-! Checks of the sequencing API on nonempty models. -/

namespace Silmaril.Semantics.PwT

variable (x : Loc) (α : ThreadId)

private def put (x : Loc) : Stmt := .write x .relaxed (.val 1)

-- Rebracket a derivation with two distinct writes and keep its result.
example : Denotes α (.seq (put x) (.seq (put x) .skip)) (literalWrites [0, 1] α x 1) :=
  seq_assoc1 ((skip_seq_id_right _ _ _).mpr (repeated_store_separates α x 1).1)

-- Distribute a suffix across branches sharing a write with that suffix.
example (e : Expr) : Denotes α (.ite e (.seq (put x) (put x)) (.seq (put x) (put x)))
    (literalWrites [7] α x 1) := by
  have seq := repeated_store_coalesces 7 α x 1
  cases seq with
  | seq a b h => exact if_closure (.seq (if_same e a) b h)

-- A shared name with conflicting written values prevents composition.
example : ¬ Seq (buildSeq (literalWrites [7] α x 1) (literalWrites [7] α x 2)
    Nat.lt Nat.lt_irrefl Nat.lt_trans) (literalWrites [7] α x 1) (literalWrites [7] α x 2) := by
  intro h
  have agree := ((buildSeq_iff (literal_complete [7] α x 1).wf
    (literal_complete [7] α x 2).wf _ _ _).mp h).1
  have clash := agree 7 (by simp [literalWrites, Model.ofNamed]) (by simp [literalWrites, Model.ofNamed])
  simp [literalWrites, ofNamed_label] at clash

-- Keeping both names but dropping their existing order also fails.
example : ¬ Seq (buildSeq (literalWrites [0, 1] α x 1) Model.init (fun _ _ => False)
    (fun _ h => h) (fun h _ => h)) (literalWrites [0, 1] α x 1) Model.init := by
  intro h
  have ord := ((buildSeq_iff (literal_complete [0, 1] α x 1).wf init_wf _ _ _).mp h).2.1
  have edge := ord 0 (by simp [literalWrites, Model.ofNamed]) 1 (by simp [literalWrites, Model.ofNamed])
  simp [literalWrites, ofNamed_dep] at edge

end Silmaril.Semantics.PwT
