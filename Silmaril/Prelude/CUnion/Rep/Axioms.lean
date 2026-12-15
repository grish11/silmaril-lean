module

import all Silmaril.Prelude.CUnion.Rep.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Audit the union representations and the overlap examples. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.CUnion.Rep, `Silmaril.Proofs.Prelude.CUnion.Rep]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No C union declarations found"
  logInfo m!"Checked transitive axioms of {checked} C union declarations"
