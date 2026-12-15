module

import all Silmaril.Prelude.CUnion.Bridge.Tests
import all Silmaril.Prelude.CUnion.Bridge.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the runtime API, generated declarations and proofs separately from the elaborator. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.CUnion.Bridge.Defs, `Silmaril.Prelude.CUnion.Bridge.Thms,
    `Silmaril.Prelude.CUnion.Bridge.Examples, `Silmaril.Prelude.CUnion.Bridge.Tests]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[i.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No union bridge declarations found"
  logInfo m!"Checked transitive axioms of {checked} union bridge declarations"
