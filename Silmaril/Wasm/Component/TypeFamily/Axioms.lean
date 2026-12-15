module

import all Silmaril.Prelude.TypeFamily.Category
import all Silmaril.Prelude.TypeFamily.Examples
import all Silmaril.Wasm.Component.TypeFamily.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check transitive axioms of the family API, adapters and examples. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := [`Silmaril.Prelude.TypeFamily, `Silmaril.Wasm.Component.TypeFamily]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for root in roots do
    let mut count : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      count := count + 1
    if count == 0 then throwError "No declarations found in {root}"
    logInfo m!"Checked transitive axioms of {count} declarations in {root}"
