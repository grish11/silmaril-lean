module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterThms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterDefs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Binary.Core.Canonical.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire.Tests

private theorem sample {F : Frame} {name xs ws code}
    (h : Body F.entry (.int F.result) xs ws) (eq : Fold.flattenList xs = code)
    (ht : 17 + (F.params .i32).length + (F.params .i64).length < 2 ^ 32)
    (he : 8 + name.utf8ByteSize < 2 ^ 32)
    (hc : 12 + 6 * F.locals.length + 11 * code.length < 2 ^ 32)
    (hl : F.locals.length ≤ 50000) (hn : 39 + 18 * F.slots.length < 2 ^ 32) :
    let src : ByteArray := ⟨(canonical F name code).toArray⟩
    let dst : ByteArray := ⟨(named F name code).toArray⟩
    ∃ ast text p out, FromBytes src (F.core name code) ast text p out ∧
      Binary.moduleBytes out.payload = .ok src ∧ Pipeline.compile {} text.toUTF8 = .ok dst ∧
      Wasm.Binary.Core.Decode.decodeModule dst = .ok (F.core name code) := by
  subst code
  exact ⟨F.ast name ws, canonical_roundTrip h (fits_of_sizes h ht he hc) hl (namesFit_of_slots hn)⟩

/-- A nullary call with neither parameters nor locals, in either type slot. -/
public theorem zero (t : Wasm.IntType) :
    let F : Frame := ⟨fun _ => [], t, []⟩
    let code := [Wasm.Instr.call (fidx 0)]
    let src : ByteArray := ⟨(canonical F "" code).toArray⟩
    let dst : ByteArray := ⟨(named F "" code).toArray⟩
    ∃ ast text p out, FromBytes src (F.core "" code) ast text p out ∧
      Binary.moduleBytes out.payload = .ok src ∧ Pipeline.compile {} text.toUTF8 = .ok dst ∧
      Wasm.Binary.Core.Decode.decodeModule dst = .ok (F.core "" code) := by
  let F : Frame := ⟨fun _ => [], t, []⟩
  have v := F.agrees.self_call (args := []) rfl (by simp)
  have h := Body.last v rfl
  exact sample (F := F) (name := "") (code := [.call (fidx 0)]) h rfl
    (show 17 + 0 + 0 < 2 ^ 32 by decide) (by decide) (show 12 + 6 * 0 + 11 * 1 < 2 ^ 32 by decide)
    (show 0 ≤ 50000 by decide) (show 39 + 18 * 0 < 2 ^ 32 by decide)

/-- Mixed parameters, coalesced locals and two calls. Both signed literals
range over their entire bit width. -/
public theorem nested (a : BitVec 32) (b : BitVec 64) :
    let F : Frame := ⟨fun t => if t == .i32 then [.i64] else [.i32, .i64], .i64, [.i32, .i64, .i64]⟩
    let k : Wasm.LocalIdx := ⟨Convert.idx 4⟩
    let code := [Wasm.Instr.intConst .i64 b, .localSet k, .intConst .i32 a,
      .localGet ⟨Convert.idx 0⟩, .localGet k, .call (fidx 0), .call (fidx 0)]
    let src : ByteArray := ⟨(canonical F "λ" code).toArray⟩
    let dst : ByteArray := ⟨(named F "λ" code).toArray⟩
    ∃ ast text p out, FromBytes src (F.core "λ" code) ast text p out ∧
      Binary.moduleBytes out.payload = .ok src ∧ Pipeline.compile {} text.toUTF8 = .ok dst ∧
      Wasm.Binary.Core.Decode.decodeModule dst = .ok (F.core "λ" code) := by
  let F : Frame := ⟨fun t => if t == .i32 then [.i64] else [.i32, .i64], .i64, [.i32, .i64, .i64]⟩
  let k : Wasm.LocalIdx := ⟨Convert.idx 4⟩
  let x := Operand.get ⟨Convert.idx 0⟩ (.int .i32)
  let y := Operand.get k (.int .i64)
  have hx : Value F.entry x := .get _ _ rfl
  have hy : Value F.entry y := .get _ _ rfl
  let inner := Operand.call (fidx 0) (.int .i64) [x, y]
  have hi : Value F.entry inner := F.agrees.self_call rfl (by simp [hx, hy])
  have ha : Value F.entry (.int .i32 a) := .int _ _
  have v := F.agrees.self_call (args := [.int .i32 a, inner]) rfl (by simp [hi, ha])
  have h := Body.put k (.int .i64 b) rfl (Body.last v rfl)
  let code := [Wasm.Instr.intConst .i64 b, .localSet k, .intConst .i32 a,
    .localGet ⟨Convert.idx 0⟩, .localGet k, .call (fidx 0), .call (fidx 0)]
  exact sample (F := F) (name := "λ") (code := code) h rfl (by decide) (by decide)
    (show 12 + 6 * 3 + 11 * 7 < 2 ^ 32 by decide) (by decide) (by decide)

meta section

private def check (F : Frame) (name : String) (code : List Wasm.Instr)
    (src : List UInt8 := canonical F name code) : Option Bool := do
  let m := F.core name code
  let b : ByteArray := ⟨src.toArray⟩
  let v ← (Input.ofBytes b).toOption
  let ast ← (Convert.decompileBytes b).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseBytes text.toUTF8).toOption
  let out ← (Pipeline.toOutput {} p).toOption
  let bare ← (Binary.moduleBytes out.payload).toOption
  let bytes ← (Pipeline.compile {} text.toUTF8).toOption
  let back ← (Wasm.Binary.Core.Decode.decodeModule bytes).toOption
  let canon ← Wasm.Binary.Core.canonical? b
  return Bridge.moduleEq v.module m && Bridge.moduleEq back m &&
    (Bridge.validateCore? out.payload).isSome && out.metadata.names == F.generatedNames &&
    bare.data.toList == canonical F name code && bare.data.toList == canon &&
    bytes.data.toList == named F name code && bare.size < bytes.size

private def nullary : Frame := ⟨fun _ => [], .i32, []⟩
private def call : Wasm.Instr := .call (fidx 0)
private def get (k : Nat) : Wasm.Instr := .localGet ⟨Convert.idx k⟩
private def put (k : Nat) : Wasm.Instr := .localSet ⟨Convert.idx k⟩
private def mixed : Frame :=
  ⟨fun t => if t == .i32 then [.i64] else [.i32, .i64], .i64, [.i32, .i64, .i64]⟩

-- Padded type-section size (9) and a trailing custom section named "z".
private def alternate : List UInt8 :=
  let bs := canonical nullary "" [call]
  bs.take 9 ++ [0x89, 0] ++ bs.drop 10 ++ [0, 3, 1, 122, 88]

#guard alternate != canonical nullary "" [call] && alternate != named nullary "" [call]
#guard check nullary "" [call] alternate == some true
#guard check nullary "" [call] (named nullary "" [call]) == some true
#guard check mixed "λ\"\n" [.intConst .i64 0x8000000000000000, put 4, .intConst .i32 0x80000000,
  get 0, get 4, call, call] == some true
#guard check mixed "max" [.intConst .i32 0x7fffffff, put 0, .intConst .i64 0x7fffffffffffffff,
  get 1, .intBinOp .i64 .rotr] == some true

-- An absolute local index requiring two LEB128 bytes.
#guard check ⟨fun _ => List.replicate 128 .i32, .i64, [.i64]⟩ "wide" [get 128] == some true
#guard (Input.ofBytes ⟨(canonical mixed "" [get 5]).toArray⟩).toOption.isNone

-- One run tests the production reader boundary without building a large input.
private def oneRun (n : Nat) : ByteArray :=
  let body := [1] ++ Wasm.Binaryen.Exe.encU n ++ [0x7F] ++ expr [call]
  let code := [1] ++ Wasm.Binaryen.Exe.encU body.length ++ body
  ⟨(Wasm.Binaryen.Exe.header ++ framed 1 (types nullary) ++ framed 3 [1, 0] ++
    framed 7 (exports "") ++ framed 10 code).toArray⟩

#guard (Wasm.Binary.Core.Decode.decodeModule (oneRun 50000)).toOption.isSome
#guard (Wasm.Binary.Core.Decode.decodeModule (oneRun 50001)).toOption.isNone

end
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire.Tests
