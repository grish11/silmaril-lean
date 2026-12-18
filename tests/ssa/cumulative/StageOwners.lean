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
  let rank := args.head? == some "rank"
  let roots := if rank then args.drop 1 else args
  let edition := if rank then `Krishnaswami7f394f5c else `Krishnaswami76b54c82
  let series := if rank then "rank" else "stage"
  let inputs := roots.toArray.map fun s => ({ module := s.toName } : Import)
  let visible ← importModules inputs {} (level := .exported)
  let full ← importModules inputs {} (level := .private)
  let entries ← IO.FS.lines s!"tests/ssa/cumulative/{series}-names.tsv"
  let mut parents : NameMap Name := {}
  let mut seen : NameHashSet := {}
  for line in entries.toList.drop 1 do
    let [stem, _, publicName, kind, previous] := line.splitOn "\t"
      | throw <| IO.userError "Malformed name index"
    let n := publicName.toName
    if seen.contains n then throw <| IO.userError s!"Repeated {n}"
    seen := seen.insert n
    let family := `Silmaril.SSA ++ edition ++ stem.toName
    let mod := family ++ (if kind == "theorem" then `Thms else `Defs)
    discard <| belongs visible n mod
    let c ← belongs full n mod
    match kind, c with
    | "structure", .inductInfo _ | "inductive", .inductInfo _ =>
      parents := parents.insert n mod
    | "noncomputable def", .defnInfo _ | "def", .defnInfo _ | "abbrev", .defnInfo _ | "instance", .defnInfo _ => pure ()
    | "theorem", .thmInfo _ =>
      -- The short standard soundness proofs specialize an earlier theorem.
      if rank && (stem.startsWith "RA." ||
          (stem.startsWith "Std." && !stem.startsWith "Std.Unif")) then
        let uses := c.getUsedConstantsAsSet
        let uniformity := if stem == "RA.Adequacy" || stem == "Std.EqPoolThrSeg" then
          `SSA.V7f394f5c.SC.Std.unif_std_seg else `SSA.V7f394f5c.SC.Std.unif_std
        unless uses.contains previous.toName && uses.contains uniformity do
          throw <| IO.userError s!"Missing specialization of {previous} in {n}"
        continue
      let body := Name.str n.getPrefix ("proof_" ++ n.getString!)
      let impl := `Silmaril.Proofs.SSA ++ edition ++ stem.toName
      let proof ← belongs full body impl
      unless proof.isTheorem && (visible.find? body).isNone do
        throw <| IO.userError s!"Missing or exposed implementation of {n}"
    | _, _ => throw <| IO.userError s!"Wrong kind of {n}"
  IO.println s!"Checked {seen.size} public commands and their owners."
  if rank then
    let rows ← IO.FS.lines "tests/ssa/cumulative/rank-generated.tsv"
    for line in rows.toList.drop 1 do
      let [_, publicName] := line.splitOn "\t" | throw <| IO.userError "Malformed generated name"
      let n := publicName.toName
      if seen.contains n then throw <| IO.userError s!"Repeated generated name {n}"
      seen := seen.insert n
      let mut parent := n.getPrefix
      while !parent.isAnonymous && (parents.find? parent).isNone do
        parent := parent.getPrefix
      let some mod := parents.find? parent | throw <| IO.userError s!"No parent of {n}"
      if n == `SSA.V7f394f5c.SC.Pool.CpReason.congr_simp then
        let impl := `Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush
        let proof ← belongs full n impl
        unless proof.isTheorem && (visible.find? n).isNone do
          throw <| IO.userError s!"Missing or exposed congruence proof {n}"
      else
        discard <| belongs visible n mod
        discard <| belongs full n mod
    IO.println s!"Checked {rows.size - 1} generated names and their owners."
