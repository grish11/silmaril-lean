module

import Lean

/-!
Check the published command index against compiler owners in an import order.
For each theorem check both sides of the header/implementation boundary.
-/

open Lean

private def belongs (env : Environment) (n mod : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {n}"
  unless env.header.moduleNames[i.toNat]! == mod do
    throw <| IO.userError s!"Wrong module for {n}, expected {mod}"
  return c

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let inputs := args.toArray.map fun s => ({ module := s.toName } : Import)
  let visible ← importModules inputs {} (level := .exported)
  let full ← importModules inputs {} (level := .private)
  let entries ← IO.FS.lines "tests/ssa/cumulative/stage-names.tsv"
  let mut seen : NameHashSet := {}
  for line in entries.toList.drop 1 do
    let [stem, _, publicName, kind, _] := line.splitOn "\t"
      | throw <| IO.userError "Malformed name index"
    let n := publicName.toName
    if seen.contains n then throw <| IO.userError s!"Repeated {n}"
    seen := seen.insert n
    let family := `Silmaril.SSA.Krishnaswami76b54c82 ++ stem.toName
    let mod := family ++ (if kind == "theorem" then `Thms else `Defs)
    discard <| belongs visible n mod
    let c ← belongs full n mod
    match kind, c with
    | "structure", .inductInfo _ | "inductive", .inductInfo _ => pure ()
    | "def", .defnInfo _ | "abbrev", .defnInfo _ | "instance", .defnInfo _ => pure ()
    | "theorem", .thmInfo _ =>
      let body := Name.str n.getPrefix ("proof_" ++ n.getString!)
      let impl := `Silmaril.Proofs.SSA.Krishnaswami76b54c82 ++ stem.toName
      let proof ← belongs full body impl
      unless proof.isTheorem && (visible.find? body).isNone do
        throw <| IO.userError s!"Missing or exposed implementation of {n}"
    | _, _ => throw <| IO.userError s!"Wrong kind of {n}"
  IO.println s!"Checked {seen.size} public commands and their owners."
