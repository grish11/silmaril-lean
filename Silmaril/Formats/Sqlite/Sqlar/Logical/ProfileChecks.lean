module

import Silmaril.Formats.Sqlite.Sqlar.Logical.Profiles

namespace Silmaril.Formats.Sqlite.Sqlar.Logical

-- The packed-input guard can remove successes but cannot add new ones.
example (w : World) : specProfile nativeListing w ≤ specProfile supported w := by
  apply specProfile_mono
  intro k n h
  cases k <;> first | exact h | rfl

example (o : Observations) (w : World) (agree : Lawful o w) :
    runProfile supported (reference_correct supported).sound (Facts.Equiv.subset agree) =
      specProfile supported w :=
  runProfile_eq (reference_correct supported) agree

-- Forget write contents only after independently specifying the full proposal.
private def names : Value → Option (List String)
  | .extracted ns _ => some ns
  | _ => none

example (o : Observations) (w : World) (sub : (facts o).Subset w.has)
    (q : Request) (ns : List String) (writes : Filesystem)
    (expected : Spec unlimited q w (.ok (.extracted ns writes))) :
    ((runProfile supported (reference_correct supported).sound sub).project names).val q (some ns) ↔
      evalUsing Reference.leanZlib supported q o = .ok (.ok (.extracted ns writes)) :=
  runProfile_project_iff names supported _ sub expected

#print axioms successes_functional
#print axioms successes_mono
#print axioms specProfile_mono
#print axioms runProfile_le
#print axioms runProfile_eq
#print axioms runProfile_project_iff

end Silmaril.Formats.Sqlite.Sqlar.Logical
