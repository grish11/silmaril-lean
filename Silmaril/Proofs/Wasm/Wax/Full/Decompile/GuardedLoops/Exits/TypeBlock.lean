module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Context
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Elaborate

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

section

open Elab
open GuardedLoops.Source (LoopSites readLocal update)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store cell typedGet typedStep)

attribute [local cbv_opaque] store stack Nat.add Store.make Store.get List.lookup Elab.seqWith
set_option maxRecDepth 8192

attribute [local cbv_opaque] Mode.run Mode.check List.take List.drop

theorem typeLoop (l : LoopSites) {m : Mode} {g r b v ls bs ts e}
    (get : m.run (readLocal "n" l.guard) e (scopedState g r ls) =
      .ok (typedGet "n" l.guard g, scopedState (g + 1) r ls))
    (same : bs.length = ts.length)
    (hs : seqWith m.run (bs ++ [update l.step l.operator]) none {} e (scopedState (g + 1) (anon :: r) ls) =
      .ok ((ts ++ [typedStep l.step l.operator b], #[], true), scopedState (3 + (b + 2)) (anon :: v) ls)) :
    elabDescWith cfg m.run m.check (loop bs l) e (scopedState g r ls) =
      .ok (typedLoop g b ts l, scopedState (3 + (b + 2)) v ls) := by
  have cg : (store (g + 1)).get g = .valtype i32 := cell (by omega)
  conv at get => lhs; cbv
  conv at hs => lhs; cbv
  cbv
  erw [get]
  cbv
  erw [cg]
  cbv
  erw [hs]
  have ht (t : TypedInstr) : (ts ++ [t]).take bs.length = ts := by simp [same]
  have hd (t : TypedInstr) : (ts ++ [t]).drop bs.length = [t] := by simp [same]
  conv at hd => intro t; lhs; cbv
  conv at ht => intro t; lhs; cbv
  cbv
  erw [hd]
  cbv
  erw [ht]

end

open Elab GuardedLoops.Source
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store)

attribute [local cbv_eval] holeEvents_eq
attribute [local cbv_opaque] Mode.run Mode.check store joinExits Nat.add List.replicate
set_option maxRecDepth 8192

theorem typeBlock {x bs ts ls r v k g b e} (z : Site) (l : LoopSites) (m : Mode)
    (h : m.run (loop bs l) e (scopedState g (collectedAt x 0 :: r) ls) =
      .ok (typedLoop g b ts l, scopedState (3 + (b + 2)) (collectedAt x k :: v) ls)) :
    elabDescWith cfg m.run m.check (namedBlock x z l bs) e (scopedState g r ls) =
      .ok (typedBlock x z (typedLoop g b ts l), scopedState (3 + (b + 2)) v ls) := by
  conv at h => lhs; cbv
  cbv
  erw [h]
  cbv
  erw [join]
  cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
