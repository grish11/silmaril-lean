module

import all Silmaril.Prelude.LayoutTree.Normal.Examples
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.LayoutTree.Normal.Evidence,
    `Silmaril.Prelude.LayoutTree.Normal.Shape, `Silmaril.Prelude.LayoutTree.Normal.Thms,
    `Silmaril.Prelude.LayoutTree.Normal.Family, `Silmaril.Prelude.LayoutTree.Normal.Examples,
    `Silmaril.Proofs.Prelude.LayoutTree.Normal.Shape, `Silmaril.Prelude.TypeFamily.Union.Defs]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} transitively uses {ax}"
    count := count + 1
  if count == 0 then throwError "Missing layout bridge declarations"
  logInfo m!"Checked axioms of {count} layout bridge declarations"
