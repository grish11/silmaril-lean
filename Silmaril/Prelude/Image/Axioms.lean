module

import Silmaril.Prelude.Blob.Bytemuck.Thms
import Silmaril.Prelude.Blob.Codec.Thms
import Silmaril.Prelude.Blob.Facts.Thms
import Silmaril.Prelude.Blob.Language.Thms
import Silmaril.Prelude.Blob.Order.Thms
import Silmaril.Prelude.Framing.Thms
import Silmaril.Prelude.Unicode.Thms
import Silmaril.Prelude.IEEE754.Thms
import Silmaril.Prelude.SQLite.Abstract.Thms
import Silmaril.Prelude.SQLite.Number.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the imported value APIs against the standard ceiling in `policy.toml`. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let topics := [`Silmaril.Prelude.Image, `Silmaril.Prelude.Read,
    `Silmaril.Prelude.Framing, `Silmaril.Proofs.Prelude.Framing,
    `Silmaril.Prelude.Unicode, `Silmaril.Proofs.Prelude.Unicode,
    `Silmaril.Prelude.Blob, `Silmaril.Prelude.IEEE754, `Silmaril.Prelude.SQLite]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless topics.any (·.isPrefixOf owner) do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No value API declarations found"
  logInfo m!"Checked transitive axioms of {checked} value API declarations"
