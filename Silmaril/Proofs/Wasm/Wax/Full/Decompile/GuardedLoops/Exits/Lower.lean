module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Runs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Emit
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Post
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Elaborate
import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Slots (start decls)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (pool)
open GuardedLoops.Source (Site Sites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store)

attribute [local cbv_eval] Std.Legacy.Range.forIn_eq_forIn_range' Elab.holeEvents_eq
attribute [local cbv_opaque] Elab.elabWith Elab.elabAt Lower.lowerAt Elab.joinExits
  pool decls Tree.layout count printedCode around Lower.fieldInstrs Lower.synthesizedFields store Nat.add List.replicate
  Lower.GC.lane
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem emitFull (L : Lower.GC.LEnv) (i : TypedInstr) :
    Source.emitWhile (Lower.lanesWith L).tail i = Lower.lowerAt (Lower.lanesWith L) Lower.dispatchFuel i := by
  change Lower.lowerAt (Lower.lanesWith L) _ i = _
  rw [Lower.Total.lowerAt_lanesWith, Lower.Total.lowerAt_lanesWith]

theorem lowerTree {w : Root} {nm p bs} (source : Arm (w.names nm) p bs) (post : Site) (l : Sites) :
    ∃ x is, x ∉ w.names nm ∧ Printed (w.names nm) start x p is ∧
      Lower.lowerModule (located nm bs post l w) = .ok (printedModule p nm x is w) := by
  have cleanTypes := @noTypes w nm p start
  have cleanSynth := @noSynth w nm p start
  cases w
  case' wrapped => obtain ⟨ts, b, v, ha, hs⟩ := root source l
  case' bare => obtain ⟨ts, b, ha, hs⟩ := bareRoot source l
  all_goals
    obtain ⟨x, is, hx, shape, run⟩ := outerTree ha l.inner
    refine ⟨x, is, hx, shape, ?_⟩
    generalize h : Lower.lowerModule _ = r
    conv at h => lhs; cbv; simp only [Elab.elabFuncWithBody]; cbv
    conv at h => lhs; rw [Elab.elabWith]; cbv
    conv at hs => intro e; lhs; cbv
    -- A wrapped root enters one more elaboration frame and joins its exits.
    first
    | rw [hs] at h
    | conv at h => lhs; rw [Elab.elabAt]; cbv
      rw [hs] at h
    conv at h => lhs; cbv
    try erw [join] at h
    conv at h => lhs; cbv
    have tail := Source.afterOne post l (b + 2)
    conv at tail => intro e; lhs; cbv
    rw [tail] at h
    conv at h => lhs; cbv
    have out (L : Lower.GC.LEnv) (info : TypeInfo) := run _ info (stable L)
    -- Bare lowering dispatches the loop directly at the module budget.
    first
    | conv at out => intro env info; lhs; cbv
      conv at h => lhs; rw [Lower.lowerAt]; cbv
      erw [out] at h
    | simp only [emitFull] at out
      conv at out => intro env info; lhs; cbv
      erw [out] at h
    conv at h => lhs; cbv; rw [Lower.lowerAt]; cbv; rw [Lower.lowerAt]; cbv
    have hd := List.reverse_reverse (decls (count p.layout))
    conv at hd => lhs; cbv
    erw [hd] at h
    have hr := cleanTypes shape
    have hn := cleanSynth shape
    conv at hr => lhs; unfold printedModule printedCode; cbv
    erw [hr] at h
    conv at h => lhs; cbv
    conv at hn => intro f sigs d; lhs; unfold printedModule printedCode; cbv
    erw [hn] at h
    conv at h => lhs; cbv
    rw [←h]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
