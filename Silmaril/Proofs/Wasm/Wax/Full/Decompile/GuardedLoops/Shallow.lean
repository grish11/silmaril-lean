module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Dispatch

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open GuardedLoops.Slots (stmt LocatedOp)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (Live Bindings typed push cost)
open Elab
open GuardedLoops.Source (Site branch update readLocal)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source
  (store cell addCell typedStep typedExit typedGet)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
@[local cbv_eval] private theorem val (loc : Loc) (env : ModuleEnv) (s : State) :
    resolveValType loc .i32 env s = .ok (i32, s) := by cbv

attribute [local cbv_opaque] store stack deliver Nat.add Store.make Store.get List.lookup
private theorem latest (j : Nat) : (store (j + 1)).get j = .valtype i32 := cell (by omega)
private theorem prev (j : Nat) : (store (j + 1 + 1)).get j = .valtype i32 := cell (by omega)

private theorem modes {u : Mode} (h : u.enough 0) :
    u = .dispatch 0 ∨ u = .dispatch 1 ∨ u = .dispatch 2 ∨
    (∃ n : Nat, u = .dispatch n.succ.succ.succ) ∨ ∃ n : Nat, u = .fallback n.succ.succ.succ := by
  cases u with
  | dispatch n => rcases n with _|_|_|n <;> simp
  | fallback n =>
    right; right; right; right
    exact ⟨n - 3, by simp only [Mode.enough] at h; congr 1; omega⟩

theorem getOne {u : Mode} (hu : u.enough 0) (z : Loc) (j k r : Nat) (e : ModuleEnv) {ls : Slots.Bindings}
    (live : ∃ b, ls.lookup "n" = some b ∧ b.cell < j) :
    u.run (readLocal "n" z) e (state j k r ls) =
      .ok (typedGet "n" z j, state (j + 1) k r ls) := by
  obtain ⟨a, hn, i⟩ := live
  have na := cell i
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hn] | erw [na] | erw [addCell])

theorem one {u : Mode} (hu : u.enough 0) (m : LocatedOp) (j : Nat) (k r : Nat) (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (stmt m) e (state (3 + j) k r ls) =
      .ok (typed j m, state (3 + (j + cost m.1)) k r (push ls j m)) := by
  obtain ⟨⟨a, hn, i⟩, ⟨b, hk, t⟩⟩ := live
  have na := cell i
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals rcases m with ⟨_ | _ | _, z⟩ <;>
    repeat' (cbv; first | erw [hn] | erw [hk] | erw [na] | erw [kb] | erw [addCell] | erw [latest])
  all_goals cbv

theorem exitOne {u : Mode} (hu : u.enough 0) (z : Site) (j : Nat) (k r : Nat) (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (branch z) e (state (3 + j) k r ls) = .ok (typedExit z j, state (3 + (j + 1)) k (r + 1) ls) := by
  obtain ⟨b, hk, t⟩ := live.k
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hk] | erw [kb] | erw [addCell] | erw [latest])
  all_goals have hd := delivered z.whole z.left k r
  all_goals conv at hd => intro hooks env n xs; lhs; cbv
  all_goals cbv
  all_goals erw [hd]
  all_goals cbv

theorem stepOne {u : Mode} (hu : u.enough 0) (z : Site) (o : Loc) (j : Nat) (k r : Nat) (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (update z o) e (state (3 + j) k r ls) =
      .ok (typedStep z o j, state (3 + (j + 2)) k r ls) := by
  obtain ⟨⟨a, hn, i⟩, ⟨b, hk, t⟩⟩ := live
  have na := cell i
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hn] | erw [hk] | erw [na] | erw [kb] | erw [addCell] | erw [latest] | erw [prev])
  all_goals cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
