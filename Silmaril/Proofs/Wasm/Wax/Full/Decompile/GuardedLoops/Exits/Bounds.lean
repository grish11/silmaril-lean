module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Complete
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Binary MultiFnFrame GuardedLoops.Wire
open GuardedLoops.Slots (Cursor start advance leave)

private theorem enough (t : Trail) (p : Tree) (c : Cursor) :
    bindings p.layout + 3 * depth p.layout ≤ (bodyBytesAt t c p).length := by
  induction p generalizing t c with
  | step | exit => simp [Tree.layout, bindings, depth]
  | before _ p ih =>
    have := ih t c
    simp only [Tree.layout, bodyBytesAt, List.length_append]; omega
  | op a p ih =>
    have := ih t (advance c a)
    cases a <;> simp only [Tree.layout, bindings, depth, bodyBytesAt, bytesOfPair,
      List.length_append, List.length_cons, List.length_nil] <;> omega
  | nest q p iq ip =>
    have := iq (.wrapped t) c
    have := ip t (leave c (finish c q.layout))
    simp only [Tree.layout, bindings, depth, bodyBytesAt, blockBytes, loopBytes,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | bare q p iq ip =>
    have := iq (.bare t) c
    have := ip t (leave c (finish c q.layout))
    simp only [Tree.layout, bindings, depth, bodyBytesAt, loopBytes,
      List.length_append, List.length_cons, List.length_nil]
    omega

theorem limits {w : Root} {p} (s : Scoped w.arity p) (hc : CanWrite p w) : Limits p := by
  have deep := span s
  have small := enough .base p start
  have num : count p.layout = bindings p.layout := by simp [count, size, start]
  cases w <;> {
    simp [CanWrite, codeContent, payload, entryBytes, funcBytes, exprBytes, rootBytes, blockBytes, loopBytes] at hc
    unfold bodyBytes at hc
    simp only [Root.arity] at deep
    unfold GuardedLoops.Exits.Limits; omega
  }

theorem frameFits {w : Root} {p} (s : Scoped w.arity p) (h : CanWrite p w) : MultiFnFrame.Fits (payload p w) [exprBytes p w] := by
  have body : (funcBytes (List.replicate (count p.layout) .i32) (exprBytes p w)).length < 2 ^ 32 := by
    simp [CanWrite, codeContent, payload, entryBytes] at h
    omega
  have cnt : count p.layout < 2 ^ 32 := by have := (limits s h).1; omega
  constructor <;> first | exact h | simp [payload, target]
  all_goals first | exact body | exact cnt | cbv

theorem frameShell (w : Root) (p : Tree) : Shell (payload p w) := by
  constructor <;> simp [payload, target, numVal]
  exact ⟨[.i32, .i32], [], rfl, by simp, by simp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
