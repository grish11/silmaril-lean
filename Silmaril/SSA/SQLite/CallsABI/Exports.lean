module

public meta import Lean.Elab.Command

/-! Name resolution for the SQLite call headers. -/

open Lean Elab Command in
/-- Export one public header under the SQLite namespace, including its
constructors, recursors, projections and derived instances. As with
`export`, both spellings resolve to one kernel constant. -/
public meta def Silmaril.SSA.SQLite.CallsABI.exportModule (src : Name) : CommandElabM Unit := do
  let root := `Silmaril.SSA.CallsABI
  let mut env ← getEnv
  let some idx := env.getModuleIdx? src | throwError "Missing import {src}"
  unless root.isPrefixOf src && env.header.modules[idx.toNat]!.isExported do
    throwError "Expected a public CallsABI import, got {src}"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    unless root.isPrefixOf n && (env.setExporting true).contains n do continue
    let a := n.replacePrefix root `Silmaril.SSA.SQLite.CallsABI
    if env.contains a || !(getAliases env a false).isEmpty then
      throwError "Conflicting call interface names {a} and {n}"
    env := addAlias (env.registerNamespace a.getPrefix) a n
  setEnv env
