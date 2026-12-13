module

public import Silmaril.Project.Registry.Defs

/-! Read the class and instance registrations persisted in the selected modules' oleans.
The generated dump driver loads private imports too. Its own imports need not be project roots. -/

public meta section

namespace Silmaril.Project
open Lean Meta Elab Command

private def importClosure (env : Environment) (roots : Array Name) : MetaM (Array ModuleIdx) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut mods := #[]
  while let some m := todo.back? do
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let some idx := env.getModuleIdx? m | throwError "class index: missing import {m}"
    mods := mods.push idx
    for dep in env.header.moduleData[idx.toNat]!.imports do
      todo := todo.push dep.module
  return mods

private def declFields (env : Environment) (decl : Name) : MetaM (List (String × Json)) := do
  let some idx := env.getModuleIdxFor? decl
    | throwError "class index: missing declaration {decl}"
  return [("decl", .str decl.toString), ("module", .str env.header.moduleNames[idx.toNat]!.toString)]

private structure Rules where
  targets : Std.HashMap Name Name := {}
  registrations : Std.HashSet String := {}

private def Rules.add (rules : Rules) (decl target mod : Name) (kind scope : String)
    (priority : Nat) : MetaM Rules := do
  if let some prev := rules.targets[decl]? then
    unless prev == target do throwError "class index: conflicting targets for {decl}"
  let row := objLine [
    ("decl", .str decl.toString), ("registration_module", .str mod.toString),
    ("kind", .str kind), ("scope", .str scope), ("priority", toJson priority)]
  return ⟨rules.targets.insert decl target, rules.registrations.insert row⟩

private def classIndex (roots : Array Name) : MetaM String := do
  let env ← getEnv
  let mods ← importClosure env roots
  let mut classes : Std.HashSet Name := {}
  for idx in mods do
    for e in classExtension.getModuleEntries env idx do
      classes := classes.insert e.name
  let mut rules : Rules := {}
  for idx in mods do
    let mod := env.header.moduleNames[idx.toNat]!
    -- Module entries retain provenance and dormant scopes, unlike the active instance map.
    for entry in instanceExtension.ext.getModuleEntries env idx do
      let (kind, scope, e) : String × String × InstanceEntry := match entry with
        | .global e => ("global", "", e)
        | .scoped ns e => ("scoped", ns.toString, e)
      let some decl := e.globalName? | continue
      -- Lean has already removed the binders to construct the discrimination key.
      let target ← match (e.keys[0]? : Option InstanceKey) with
        | some (.const c _) => pure c
        | _ =>
          let some c ← isClass? (← getConstInfo decl).type
            | throwError "class index: unknown target for {decl}"
          pure c
      rules ← rules.add decl target mod kind scope e.priority
    for e in defaultInstanceExtension.getModuleEntries env idx do
      rules ← rules.add e.instanceName e.className mod "default" "" e.priority
  let cs ← classes.toArray.mapM fun c => do
    return objLine (← declFields env c)
  let insts ← rules.targets.toArray.mapM fun (decl, target) => do
    unless classes.contains target do
      throwError "class index: unregistered target {target} for {decl}"
    return objLine ((← declFields env decl) ++ [("class_decl", .str target.toString)])
  let sorted (rows : Array String) := linesArray (rows.qsort (· < ·))
  return "{\"classes\": " ++ sorted cs ++ ", \"instances\": " ++ sorted insts ++
    ", \"registrations\": " ++ sorted rules.registrations.toArray ++ "}"

elab "#silmaril_dump " path:str " [" mods:ident,* "]" : command => do
  let text ← liftTermElabM <| withoutExporting do
    let index ← classIndex (mods.getElems.map (·.getId))
    dumpTextWith [("class_index", index)]
  IO.FS.writeFile path.getString text
  logInfo m!"wrote {path.getString}"

end Silmaril.Project
