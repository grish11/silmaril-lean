module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Core
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

private theorem flat {c : GuardedLoops.Slots.Cursor} {p : Tree} (s : Scoped 1 p)
    (f : depth p.layout = 0) : instructions c p = coreArm c 2 p.layout := by
  induction p generalizing c with
  | exit i =>
    have : i = 0 := by unfold Scoped at s; omega
    subst i; rfl
  | op a p ih => simp [instructions, Tree.layout, coreArm, ih s f]
  | nest => simp [Tree.layout, depth] at f

private theorem blocked {c : GuardedLoops.Slots.Cursor} (p : Tree) (h : c.Valid)
    (g : depth p.layout ≠ 0) : readArm c 2 (numeric c p) = none := by
  induction p generalizing c with
  | exit => exact (g rfl).elim
  | op a p ih =>
    simp [numeric, GuardedLoops.Slots.pair, readArm, identifies a c h, ih (Slots.nextValid c h a).1 g]
  | nest => simp [numeric, enclose, readArm]

theorem overlap {m p} (h : recover m = some p) :
    inverse? m = if depth p.layout = 0 then some p.layout else none := by
  obtain ⟨s, hf, rfl⟩ := (exactCore ..).mp h
  split
  · rename_i f
    apply (inverse ..).mpr
    refine ⟨⟨hf.1, by simp [f]⟩, ?_⟩
    simp [core, moduleCore, flat s f]
  · rename_i g
    have eq : Bridge.toTarget (core p) = .ok (payload p) := (Bridge.toCoreModule_eq_ok ..).mp (projection p hf)
    have reject := blocked p Slots.initial g
    simp [inverse?, eq, Except.toOption, payload, codeOf, enclose, wrap, reject]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
