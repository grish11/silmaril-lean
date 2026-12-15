module

import all Silmaril.Prelude.LocatedLayout.Examples
import all Silmaril.Prelude.LocatedLayout.Rep.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom ceiling for located layouts and their proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Prelude.LocatedLayout, `Silmaril.Proofs.Prelude.LocatedLayout]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No located layout declarations found"
  logInfo m!"Checked transitive axioms of {checked} located layout declarations"
