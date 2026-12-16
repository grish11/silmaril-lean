module

public import Silmaril.SSA.SQLite.LLVMLifting.Views.Defs

public section

namespace Silmaril.SSA.SQLite.LLVMLifting.Views

open CallsABI.Nominal (View Dialect)

variable {f : Fixture} {text : String} {d : Dialect}

theorem check_iff :
    (check? f text d).isSome = true ↔
      f.body.render f.name = text ∧ Tagged.Matches f d.body ∧ Covers f d := by
  unfold check?
  split <;> simp_all [Tagged.check_iff]

theorem Binding.permitted (r : Binding f text d) (v : View) :
    f.body.Permitted (v.body d.body).eraseEnv := by
  rw [(interface d v).2]
  exact r.source.permitted

theorem catalog_checked :
    Examples.catalog.all (fun f => (check? f f.emitted (required f)).isSome) = true := by
  decide +kernel

theorem catalog_compilation (v : View) :
    (Examples.catalog.filter fun f =>
      ((check? f f.emitted (required f)).bind (·.compile? v)).isNone).map Fixture.name =
        ["sqlite3MemRoundup"] := by cases v <;> decide +kernel

end Silmaril.SSA.SQLite.LLVMLifting.Views
