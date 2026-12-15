module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

/-! Embed the checked module into the anonymous target and apply the production inverse law. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Binary.Decode.NumericGroups Bridge

private theorem numeric (s : Signature) : toTargetRec (coreSingle s) = .ok (single s) := by
  simp [toTargetRec, coreSingle, single, Binary.MultiFnFrame.shellRec, mapRes, toTargetSub,
    toTargetComp, toTargetFunc, bind, Except.bind, value, List.map_map, Function.comp_def]

private theorem run (ss : List Signature) (tail : List Wasm.RecType) (ts : List Target.BRecType)
    (h : mapRes toTargetRec tail = .ok ts) :
    mapRes toTargetRec (ss.map coreSingle ++ tail) = .ok (ss.map single ++ ts) := by
  induction ss with
  | nil => exact h
  | cons s ss ih =>
    simp only [List.map_cons, List.cons_append, mapRes, numeric, ih]
    rfl

public theorem project (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    toCoreModule (typesModule pre post) = .ok (coreModule pre post hs, Layout.plain (coreModule pre post hs)) := by
  apply toCoreModule_toTarget
  have hp : mapRes toTargetRec (post.map coreSingle) = .ok (post.map single) := by
    simpa using run post [] [] rfl
  have hg {n : Nat} (hn : n + 1 < 2 ^ 32) : toTargetRec (corePair n hn) =
      .ok (Validate.StructPair.group (n + 1) n) := by rfl
  have ht : mapRes toTargetRec (coreModule pre post hs).types = .ok (typesModule pre post).types := by
    apply run
    simp only [mapRes, hp, hg]
    rfl
  unfold toTarget toTargetModule
  rw [ht]
  with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
