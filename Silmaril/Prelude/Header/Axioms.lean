module

import all Silmaril.Prelude.Header.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check all declarations imported from the image categories and header topic against the
standard transitive axiom ceiling in `policy.toml`. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Prelude.Image.Composition, `Silmaril.Prelude.Image.Category,
    `Silmaril.Prelude.Header]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No image and header declarations found"
  logInfo m!"Checked transitive axioms of {checked} image and header declarations"
