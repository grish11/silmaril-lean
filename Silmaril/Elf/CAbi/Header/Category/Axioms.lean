module

import Silmaril.Elf.CAbi.Header.Category.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check transitive assumptions of the ELF main header image API. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Elf.CAbi.Header.Wire, `Silmaril.Elf.CAbi.Header.Images,
    `Silmaril.Elf.CAbi.Header.Category, `Silmaril.Proofs.Elf.CAbi.Header.Wire,
    `Silmaril.Proofs.Elf.CAbi.Header.Images]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless topics.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No ELF header declarations found"
  logInfo m!"Checked transitive axioms of {checked} ELF header declarations"
