module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Binary MultiFnFrame
open GuardedLoops.Slots (Cursor start)

private theorem enough (p : Plan) (c : Cursor) (d : Nat) :
    bindings p + 2 * depth p ≤ (armBytes c d p).length := by
  induction p generalizing c d with
  | exit => simp [bindings, depth]
  | op a p ih =>
    have := ih (GuardedLoops.Slots.advance c a) d
    cases a <;> simp only [bindings, depth, armBytes, bytesOfPair, List.length_append, List.length_cons, List.length_nil] <;> omega
  | child q p iq ip =>
    have := iq c (d + 2)
    have := ip (GuardedLoops.Slots.leave c (finish c q)) d
    simp only [bindings, depth, armBytes, loopBytes, List.length_append, List.length_cons, List.length_nil]; omega

theorem indices {p : Plan} (hc : CodeFits p) : GuardedLoops.Fits p := by
  have small := enough p start 2
  have num : count p = bindings p := by simp [count, size, start]
  unfold CodeFits at hc
  simp [codeContent, target, entryBytes, funcBytes, expression, loopBytes] at hc
  unfold GuardedLoops.Fits
  omega

theorem fits {p : Plan} (h : CodeFits p) : MultiFnFrame.Fits (target p) [expression p] := by
  have body : (funcBytes (List.replicate (count p) .i32) (expression p)).length < 2 ^ 32 := by
    unfold CodeFits at h
    simp [codeContent, target, entryBytes] at h
    omega
  have cnt : count p < 2 ^ 32 := by have := (indices h).1; omega
  constructor <;> first | exact h | simp [target]
  all_goals first | exact body | exact cnt | cbv

theorem shell (p : Plan) : Shell (target p) := by
  constructor <;> simp [target, numVal]
  exact ⟨[.i32, .i32], [], rfl, by simp, by simp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
