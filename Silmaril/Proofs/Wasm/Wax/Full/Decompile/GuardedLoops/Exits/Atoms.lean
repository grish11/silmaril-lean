module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Context
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Shallow

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Slots (stmt LocatedOp)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (Live Bindings typed push cost)
open Elab
open GuardedLoops.Source (Site update readLocal)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source
  (store cell addCell typedStep typedGet)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

attribute [local cbv_eval] val
attribute [local cbv_opaque] store Counts.labels deliver Nat.add Store.make Store.get List.lookup

theorem getOne {u : Mode} (hu : u.enough 0) (z : Loc) (j : Nat) (ll : List LabelInfo) (e : ModuleEnv) {ls : Slots.Bindings}
    (live : ∃ b, ls.lookup "n" = some b ∧ b.cell < j) :
    u.run (readLocal "n" z) e (scopedState j ll ls) =
      .ok (typedGet "n" z j, scopedState (j + 1) ll ls) := by
  obtain ⟨a, hn, i⟩ := live
  have na := cell i
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hn] | erw [na] | erw [addCell])

theorem one {u : Mode} (hu : u.enough 0) (m : LocatedOp) (j : Nat) (ll : List LabelInfo)
    (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (stmt m) e (scopedState (3 + j) ll ls) =
      .ok (typed j m, scopedState (3 + (j + cost m.1)) ll (push ls j m)) := by
  obtain ⟨⟨a, hn, i⟩, ⟨b, hk, t⟩⟩ := live
  have na := cell i
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals rcases m with ⟨_ | _ | _, z⟩ <;>
    repeat' (cbv; first | erw [hn] | erw [hk] | erw [na] | erw [kb] | erw [addCell] | erw [latest])
  all_goals cbv

theorem exitOne {u : Mode} (hu : u.enough 0) (z : Site) (j : Nat) {ns x i t} (g : Visible x ns i) (v : Counts t ns)
    (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (branchTo x z) e (scopedState (3 + j) v.labels ls) = .ok (typedBranch x z j, scopedState (3 + (j + 1)) (v.record i).labels ls) := by
  obtain ⟨b, hk, t⟩ := live.k
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hk] | erw [kb] | erw [addCell] | erw [latest])
  all_goals have hd := recordExit g v z.whole z.left
  all_goals conv at hd => intro hooks env n xs; lhs; cbv
  all_goals cbv
  all_goals erw [hd]
  all_goals cbv

theorem stepOne {u : Mode} (hu : u.enough 0) (z : Site) (o : Loc) (j : Nat) (ll : List LabelInfo)
    (e : ModuleEnv) {ls : Bindings} (live : Live ls j) :
    u.run (update z o) e (scopedState (3 + j) ll ls) =
      .ok (typedStep z o j, scopedState (3 + (j + 2)) ll ls) := by
  obtain ⟨⟨a, hn, i⟩, ⟨b, hk, t⟩⟩ := live
  have na := cell i
  have kb := cell t
  rcases modes hu with rfl | rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  all_goals repeat' (cbv; first | erw [hn] | erw [hk] | erw [na] | erw [kb] | erw [addCell] | erw [latest] | erw [prev])
  all_goals cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
