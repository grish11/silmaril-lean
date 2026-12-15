module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Runs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Emit
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Post
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Elaborate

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

theorem lowerTree {nm p bs} (source : Arm [nm] p bs) (post : Site) (l : Sites) :
    ∃ x is, x ∉ [nm] ∧ Printed [nm] start x p is ∧
      Lower.lowerModule (located nm bs post l) = .ok (printedModule p nm x is) := by
  obtain ⟨ts, b, v, ha, hs⟩ := root source l
  obtain ⟨x, is, hx, shape, run⟩ := outerTree ha l.inner
  refine ⟨x, is, hx, shape, ?_⟩
  generalize h : Lower.lowerModule (located nm bs post l) = r
  conv at h => lhs; cbv; simp only [Elab.elabFuncWithBody]; cbv
  conv at h => lhs; rw [Elab.elabWith]; cbv; rw [Elab.elabAt]; cbv
  conv at hs => intro e; lhs; cbv
  rw [hs] at h
  conv at h => lhs; cbv
  erw [join] at h
  conv at h => lhs; cbv
  have tail := Source.afterOne post l (b + 2)
  conv at tail => intro e; lhs; cbv
  rw [tail] at h
  conv at h => lhs; cbv
  conv at h => lhs; rw [Lower.lowerAt]; cbv
  have out (L : Lower.GC.LEnv) (info : TypeInfo) := run _ info (stable L)
  conv at out => intro env info; lhs; cbv
  erw [out] at h
  conv at h => lhs; cbv; rw [Lower.lowerAt]; cbv; rw [Lower.lowerAt]; cbv
  have hd := List.reverse_reverse (decls (count p.layout))
  conv at hd => lhs; cbv
  erw [hd] at h
  have hr := noTypes shape
  have hn := noSynth shape
  conv at hr => lhs; unfold printedModule printedCode; cbv
  erw [hr] at h
  conv at h => lhs; cbv
  conv at hn => intro f sigs d; lhs; unfold printedModule printedCode; cbv
  erw [hn] at h
  conv at h => lhs; cbv
  rw [←h]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
