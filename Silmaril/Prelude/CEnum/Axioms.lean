module

import all Silmaril.Prelude.CEnum.Examples
import all Silmaril.Prelude.CEnum.Diagnostics
import all Silmaril.Prelude.CEnum.Equiv
import all Silmaril.Prelude.CEnum.LayoutRepTests
import all Silmaril.Prelude.CEnum.LayoutRep
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the executable interfaces, theorems and generated instances. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.CEnum.Defs, `Silmaril.Prelude.CEnum.Flags,
    `Silmaril.Prelude.CEnum.Thms, `Silmaril.Prelude.CEnum.Equiv, `Silmaril.Prelude.CEnum.Examples,
    `Silmaril.Prelude.CEnum.LayoutRep, `Silmaril.Prelude.CEnum.LayoutRepTests,
    `Silmaril.Prelude.CEnum.Diagnostics]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No C enum declarations found"
  logInfo m!"Checked transitive axioms of {checked} C enum declarations"
