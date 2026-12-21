module

public import Silmaril.Semantics.SQLite.Relational.Addition.Defs

public section

namespace Silmaril.SQLite.Relational.Addition.Proofs

open Silmaril.SQLite.Relational.Substitution

/-- The INTEGER branch returns `a + b` (Substitution/Defs.lean lines 322–327).
Only the bounds on the sum are needed for its readback. See `Int64.toInt_add`
in Init/Data/SInt/Lemmas.lean lines 2017–2018 and `Int.bmod_eq_of_le` in
Init/Data/Int/DivMod/Lemmas.lean lines 2914–2916. -/
theorem sqlArith_add_exact_proof (a b : Int64)
    (_aLo : 0 ≤ a.toInt) (_aHi : a.toInt ≤ 9223372036854775807)
    (_bLo : 0 ≤ b.toInt) (_bHi : b.toInt ≤ 9223372036854775807)
    (lo : 0 ≤ a.toInt + b.toInt) (hi : a.toInt + b.toInt ≤ 9223372036854775807) :
    ∃ n : Int64, n.toInt = a.toInt + b.toInt ∧
      sqlArith .add (.integer a) (.integer b) = .ok (.integer n) := by
  refine ⟨a + b, ?_, rfl⟩
  rw [Int64.toInt_add]
  apply Int.bmod_eq_of_le
  · exact Int.le_trans (by decide) lo
  · exact Int.lt_of_le_of_lt hi (by decide)

end Silmaril.SQLite.Relational.Addition.Proofs
