module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Independent check of the two releases of Neel Krishnaswami's RA proofs
and their new composition. Closure traversal and replay follow
[the guarded-join audit](../guarded-liberal-join/Audit.lean). -/

open Lean

private def topic := `SSA.RAGhostFree
private def api := `Silmaril.SSA.RAGhostFree
private def proofs := `Silmaril.Proofs.SSA.RAGhostFree.Exits
private def client := `tests.ssa.«ra-ghost-free».Client
private def older := `Silmaril.SSA.KrishnaswamiRoTot.RA.EraseTyped.Thms
private def current := `Silmaril.SSA.Krishnaswami7f394f5c.RA.AdequacyRuns.Thms

private def owners : List (Name × List Name) := [
  (older, [`SSA.V029ee33c.RAV.run_triple_er_mach_std, `SSA.V029ee33c.RAV.run_tripleTotal_er_mach_std]),
  (current, [`SSA.V7f394f5c.RAV.run_triple_std, `SSA.V7f394f5c.RAV.run_tripleTotal_std]),
  (`Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms, [`SSA.V7f394f5c.SC.Std.unif_std]),
  (`Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Defs,
    [`SSA.V029ee33c.Ref.CRule, `SSA.V029ee33c.Ref.CDerOn]),
  (`Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Rules.Defs, [`SSA.V029ee33c.Ref.CDer.eqEffectReg]),
  (`Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Defs, [`SSA.Designated.Ref.exitPost, `SSA.Designated.Ref.exitPostT]),
  (`Silmaril.SSA.KrishnaswamiDec16.RA.Act.Defs, [`SSA.RAV.mach]),
  (`Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Defs, [`SSA.RAV.RPoolTripleV, `SSA.RAV.RPoolTripleTotalV]),
  (`Silmaril.SSA.KrishnaswamiStep2.RA.EraseTyped.Thms, [`SSA.Vff77e904.RAV.overT_rstutters]),
  (`Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms, [`SSA.Designated.Ref.CTm.perases_erased]),
  (`Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.EraseAct.Defs, [`SSA.Designated.ETm.den₀]),
  (`Silmaril.SSA.Krishnaswami9BA.RA.EraseTyped.Thms,
    [`SSA.RAV.Over.PoolTripleV.erases, `SSA.RAV.Over.PoolTripleTotalV.erases]),
  (`Silmaril.SSA.KrishnaswamiRelabelSound.RA.EraseTyped.Thms,
    [`SSA.RelabelSound.RAV.overT_restrict_ghostIncl, `SSA.RelabelSound.ETm.exitsV_den₀_iff,
     `SSA.RelabelSound.ETm.poolTripleV_den₀_iff, `SSA.RelabelSound.ETm.poolTripleTotalV_den₀_iff]),
  (`Silmaril.SSA.Krishnaswami9BA.RA.Erase.Thms,
    [`SSA.RAV.RErases.exitsV_left, `SSA.RAV.RErases.exitsV_right, `SSA.RAV.outR_eq_of_perases]),
  (api ++ `Defs, [`SSA.RAGhostFree.entries, `SSA.RAGhostFree.source, `SSA.RAGhostFree.target]),
  (api ++ `Thms, [`SSA.RAGhostFree.upPre_nonempty, `SSA.RAGhostFree.run_triple,
    `SSA.RAGhostFree.run_tripleTotal, `SSA.RAGhostFree.outcomes, `SSA.RAGhostFree.exits_iff]),
  (proofs, [`SSA.RAGhostFree.Proofs.outcomes, `SSA.RAGhostFree.Proofs.exits])]

private def used (c : ConstantInfo) (refs : List Name) : IO Unit := do
  let some body := c.value? true | throw <| IO.userError s!"Missing body for {c.name}"
  let cs := body.getUsedConstantsAsSet
  for n in refs do
    unless cs.contains n do throw <| IO.userError s!"Missing direct reference from {c.name} to {n}"

private def check (order : Array Name) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules imports {} (level := .private)
  let visible ← importModules imports {} (level := .exported)
  let mut expected : Std.HashMap Name Name := {}
  for (owner, names) in owners do
    for n in names do
      unless env.contains n && env.getModuleIdxFor? n == env.getModuleIdx? owner do
        throw <| IO.userError s!"Wrong owner for {n}"
      if topic.isPrefixOf n && (visible.contains n != (owner != proofs)) then
        throw <| IO.userError s!"Wrong visibility for {n}"
      expected := expected.insert n owner
  let mut roots : NameHashSet := {}
  let mut tests : Std.HashMap Name ConstantInfo := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || m.module == proofs || m.module == client do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
    for c in data.constants do
      if roots.contains c.name then throw <| IO.userError s!"Duplicate topic name {c.name}"
      roots := roots.insert c.name
      expected := expected.insert c.name m.module
      if m.module == client && c.isTheorem then
        tests := tests.insert (privateToUserName c.name) c
  for n in [`typed, `recovered, `guarded_out, `admitted, `current, `bare, `old_total, `old_part,
      `read_grade, `read_seven, `live_frame, `total, `part, `progress, `erasure, `actual_exit, `source_exit, `inhabited_post,
      `missing_entry, `missing_return_split] do
    unless tests.contains (topic ++ `Client ++ n) do throw <| IO.userError s!"Missing test {n}"
  used tests[`SSA.RAGhostFree.Client.recovered]! [`SSA.V029ee33c.Ref.CDer.eqEffectReg]
  used tests[`SSA.RAGhostFree.Client.read_grade]!
    [`SSA.V029ee33c.Ref.CDer.eqEffectReg, `SSA.V029ee33c.SC.Std.prog3_eq, `SSA.V029ee33c.SC.Std.readFree_der]
  used tests[`SSA.RAGhostFree.Client.old_total]! [`SSA.V029ee33c.RAV.run_tripleTotal_er_mach_std]
  used tests[`SSA.RAGhostFree.Client.old_part]! [`SSA.V029ee33c.RAV.run_triple_er_mach_std]
  for (n, prior, erase, restrict) in [
      (`run_triple, `SSA.V7f394f5c.RAV.run_triple_std, `SSA.RAV.Over.PoolTripleV.erases,
        `SSA.RelabelSound.ETm.poolTripleV_den₀_iff),
      (`run_tripleTotal, `SSA.V7f394f5c.RAV.run_tripleTotal_std, `SSA.RAV.Over.PoolTripleTotalV.erases,
        `SSA.RelabelSound.ETm.poolTripleTotalV_den₀_iff)] do
    used (env.find? (topic ++ n)).get! [prior, erase, restrict, `SSA.Vff77e904.RAV.overT_rstutters,
      `SSA.Designated.Ref.CTm.perases_erased, `SSA.RelabelSound.RAV.overT_restrict_ghostIncl]
    used (env.find? prior).get! [`SSA.V7f394f5c.SC.Std.unif_std]
  used (env.find? `SSA.RAGhostFree.Proofs.exits).get!
    [`SSA.RAV.RErases.exitsV_right, `SSA.RAV.RErases.exitsV_left, `SSA.RelabelSound.ETm.exitsV_den₀_iff]
  let mut todo := roots.toList.toArray
  let mut all : Std.HashMap Name ConstantInfo := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some n := todo.back? do
    todo := todo.pop
    if all.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throw <| IO.userError s!"Disallowed dependency {n}"
    all := all.insert n c
    for d in c.getUsedConstantsAsSet do todo := todo.push d
    if let .inductInfo i := c then
      for d in i.all ++ i.ctors do todo := todo.push d
    if let .recInfo r := c then
      for d in r.all do todo := todo.push d
      for rule in r.rules do
        for d in rule.rhs.getUsedConstantsAsSet do todo := todo.push d
  -- Scan actual module records, including hidden names. Environment lookup
  -- alone could miss a shadowed declaration from a second module.
  let mut found : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !found.contains c.name do
          throw <| IO.userError s!"Unexpected raw owner for {c.name}: {m.module}"
        found := found.insert c.name
      let some canonical := all[c.name]? | continue
      unless canonical == c do throw <| IO.userError s!"Conflicting records for {c.name}"
      unless env.getModuleIdxFor? c.name == env.getModuleIdx? m.module do
        -- Identical regenerated match equations can occur in older imports.
        let last := c.name.getString!
        let generated := last == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
          last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
        unless c.isTheorem && generated do throw <| IO.userError s!"Repeated {c.name}"
  unless found.size == expected.size do throw <| IO.userError "Missing raw records"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Checked {found.size} owners. Replayed {roots.size} roots and {all.size} constants. Axioms {allowed.filter all.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let order := #[older, current, api ++ `Thms]
  check (order.push client)
  check (order.reverse.push client)
