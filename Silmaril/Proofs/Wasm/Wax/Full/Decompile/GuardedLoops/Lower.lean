module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Emit
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Elaborate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Post

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open GuardedLoops.Slots (start decls)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (pool)
open GuardedLoops.Source (Site Sites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store)

attribute [local cbv_eval] Std.Legacy.Range.forIn_eq_forIn_range' Elab.holeEvents_eq
attribute [local cbv_opaque] Elab.elabWith Elab.elabAt Lower.lowerAt Elab.joinExits
  pool decls count textCode around Lower.fieldInstrs Lower.synthesizedFields store Nat.add List.replicate
  Lower.GC.lane
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem lower {p bs} (source : Body p bs) (post : Site) (l : Sites) :
    ∃ x is, x ≠ "e" ∧ TextArm start x p is ∧
      Lower.lowerModule (moduleAST bs post l) = .ok (textModule p x is) := by
  obtain ⟨ts, b, v, ha, hs⟩ := root source l
  obtain ⟨x, is, hx, shape, run⟩ := outer ha l.inner
  refine ⟨x, is, hx, shape, ?_⟩
  generalize h : Lower.lowerModule (moduleAST bs post l) = r
  conv at h => lhs; cbv; simp only [Elab.elabFuncWithBody]; cbv
  conv at h => lhs; rw [Elab.elabWith]; cbv; rw [Elab.elabAt]; cbv
  conv at hs => intro e; lhs; cbv
  rw [hs] at h
  have labs : stack 0 (v + 1) = [collected (v + 1), anon] := rfl
  unfold state at h
  rw [labs] at h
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
  have hd := List.reverse_reverse (decls (count p))
  conv at hd => lhs; cbv
  erw [hd] at h
  have hr := noTypes shape
  have hn := noSynth shape
  conv at hr => lhs; unfold textModule textCode; cbv
  erw [hr] at h
  conv at h => lhs; cbv
  conv at hn => intro f sigs d; lhs; unfold textModule textCode; cbv
  erw [hn] at h
  conv at h => lhs; cbv
  rw [←h]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
