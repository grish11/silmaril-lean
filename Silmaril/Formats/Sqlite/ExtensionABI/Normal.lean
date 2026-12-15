module

public import Silmaril.Formats.Sqlite.ExtensionABI.Defs
public import Silmaril.Formats.Sqlite.ABI.Layout.Normal

/-! Extension slots are named leaves regardless of the table size or release. -/

namespace Silmaril.SqliteABI.ExtensionABI
variable {A : Type} (abi : A) [ABI.Aligned abi Atom]

public instance (s : Slot) : HasConjLayoutTreeIn abi (Object s) Atom := ⟨rfl⟩
public instance (t : Table) : HasConjLayoutTreeIn abi (Object t) Atom :=
  ⟨decide_eq_true (fun _ => rfl)⟩

example : HasConjLayoutTree V35004.sqlite3_api_routines Atom := inferInstance
example : HasConjLayoutTreeIn abi V35401.sqlite3_api_routines Atom := inferInstance
#check_failure conjOf (Object Handle.apiRoutines)

end Silmaril.SqliteABI.ExtensionABI
