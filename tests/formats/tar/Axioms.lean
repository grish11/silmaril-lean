module

import all Silmaril.Formats.Tar.Wire.Examples
import all Silmaril.Formats.Tar.Wire.Thms
import all Silmaril.Formats.Tar.Wire.Defs
import all Silmaril.Formats.Tar.Wire.Pax
import all Silmaril.Formats.Tar.Wire.Records
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : List Name := []
  let mut count : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    unless (`Silmaril.Formats.Tar.Wire).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} uses {ax}"
      unless used.contains ax do used := ax :: used
    count := count + 1
  if count == 0 then throwError "No tar wire declarations"
  logInfo m!"Audited {count} tar wire declarations, transitive axioms {used}"
