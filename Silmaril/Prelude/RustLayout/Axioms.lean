module

import all Silmaril.Prelude.RustLayout.Thms
import all Silmaril.Prelude.RustLayout.Examples
import all Silmaril.Prelude.ScalarABI.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the transitive assumptions of the scalar tables and checked layouts. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Prelude.ScalarABI, `Silmaril.Prelude.RustLayout,
    `Silmaril.Proofs.Prelude.RustLayout]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for topic in topics do
    let mut checked : Nat := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless topic.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} transitively uses {ax}"
      checked := checked + 1
    if checked == 0 then throwError "No declarations found for {topic}"
    logInfo m!"Checked transitive axioms of {checked} declarations in {topic}"
