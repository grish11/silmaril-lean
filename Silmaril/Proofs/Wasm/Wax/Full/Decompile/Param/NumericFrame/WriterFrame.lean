module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Resolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Canonical
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.ExportThms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody
open Frame.Wire Binary.MultiFnFrame Wasm.Binaryen.Exe

private theorem numeric_val (t) : numVal (bval t) = true := by cases t <;> rfl
private theorem byte_val (t) : valByte (bval t) = numTypeByte (.int t) := by cases t <;> rfl

private theorem numeric_vals (ts : List Wasm.IntType) : ∀ v ∈ ts.map bval, numVal v = true := by
  simp [numeric_val]

private theorem group (F : Frame) (t) :
    groupB F t = shellRec ((F.params t).map bval) [bval t] := by
  simp [groupB, sigB, shellRec, Function.comp_def]

theorem shell (F : Frame) (name bb) : Shell (payload F name bb) where
  imports := rfl
  tables := rfl
  memories := rfl
  tags := rfl
  globals := rfl
  start := rfl
  elem := rfl
  data := rfl
  types := by
    have hg (t) := group F t
    intro r hr
    simp only [payload, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    all_goals exact ⟨_, _, hg _, numeric_vals _, by simp [numeric_val]⟩
  exports := by simp [payload]
  locals := by simpa [payload] using numeric_vals F.locals

private theorem coalesce (ts : List Wasm.IntType) :
    Binary.coalesceLocals (ts.map bval) = (runs ts).map (fun (n, t) => (n, bval t)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, Binary.coalesceLocals, ih, runs]
    cases runs ts with
    | nil => rfl
    | cons p ps =>
      obtain ⟨n, u⟩ := p
      cases t <;> cases u <;> rfl

private theorem local_bytes (ls : List Wasm.IntType) :
    localsBytes (ls.map bval) = Frame.Wire.locals ls := by
  simp [localsBytes, vecBytes, coalesce, Frame.Wire.locals, List.flatMap_map, Bridge.uleb_eq_encU,
    byte_val]

private theorem uzero : Binary.sleb 0 = [0] := by rw [Binary.sleb]; decide
private theorem uone : Binary.sleb 1 = [1] := by rw [Binary.sleb]; decide
private theorem one : Binary.uleb 1 = [1] := by rw [Binary.uleb]; decide
private theorem two : Binary.uleb 2 = [2] := by rw [Binary.uleb]; decide

private theorem record (F : Frame) (t) : recBytes (groupB F t) = typeEntry F t := by
  simp [recBytes, groupB, sigB, vecBytes, typeEntry, byte_val, List.flatMap_map,
    Bridge.uleb_eq_encU, small (n := 1) (by decide)]
  exact List.map_eq_flatMap.symm

variable (F : Frame) (name : String) (bb : List Target.BInstr)

private theorem tySec : typeContent (payload F name bb) = Frame.Wire.types F := by
  simp [typeContent, payload, vecBytes, two, record, Frame.Wire.types]

private theorem fnSec : funcContent (payload F name bb) = [1, (tyNum F.result).toUInt8] := by
  cases e : F.result <;> simp [funcContent, payload, vecBytes, one, e, tyNum, uzero, uone]

private theorem expSec : exportContent (payload F name bb) = exports name := by
  simp [exportContent, payload, vecBytes, exportBytes, exports, uzero, Bridge.uleb_eq_encU,
    small (n := 1) (by decide), byteArray_toList]

private theorem codeSec (code) :
    codeContent (payload F name bb) [expr code] = codes F code := by
  simp [codeContent, payload, entryBytes, funcBytes, local_bytes, codes, body, Bridge.uleb_eq_encU,
    small (n := 1) (by decide)]

theorem stripped (code) : shellBytes (payload F name bb) [expr code] = canonical F name code := by
  rw [shellBytes, tySec, fnSec, expSec, codeSec]
  simp [payload, sectBytes, framed, canonical, header, Bridge.uleb_eq_encU]

theorem fits {code} (hf : Frame.Wire.Fits F name code) (hl : F.locals.length < 2 ^ 32) :
    Binary.MultiFnFrame.Fits (payload F name bb) [expr code] where
  types_len := by simp [payload]
  functions_len := by simp [payload]
  exports_len := by simp [payload]
  code_len := by simp [payload]
  arity := by
    simp [payload, groupB, sigB]
    exact ⟨arity hf .i32, arity hf .i64⟩
  fun_idx := by cases e : F.result <;> simp [payload, tyNum, e]
  names := by simpa [payload] using nameSize hf
  export_idx := by simp [payload]
  locals := by simpa [payload] using hl
  bodies := by simpa [payload, funcBytes, local_bytes, body] using bodySize hf
  type_sec := by rw [tySec]; exact hf.types
  func_sec := by rw [fnSec]; simp
  export_sec := by rw [expSec]; exact hf.exports
  code_sec := by rw [codeSec]; exact hf.codes

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
