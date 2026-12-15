module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Numeric body recognition and production round-trip samples

The parser and compiler guards below check individual modules only.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests

meta section

private def sig (ps rs : List Wasm.NumType) : Wasm.RecType :=
  ⟨[⟨true, [], .func ⟨ps.map (.num ·), rs.map (.num ·)⟩⟩]⟩

private def fn (slot : Nat) (ls : List Wasm.NumType) (code : List Wasm.Instr) : Wasm.Func :=
  ⟨⟨Convert.idx slot⟩, ls.map (.num ·), code⟩

private def get (n : Nat) : Wasm.Instr := .localGet ⟨Convert.idx n⟩
private def put (n : Nat) : Wasm.Instr := .localSet ⟨Convert.idx n⟩
private def call (n : Nat) : Wasm.Instr := .call ⟨Convert.idx n⟩

private def mixed : Wasm.Module :=
  { types := [sig [.int .i64, .float .f32, .int .i32] [.float .f64],
              sig [] [.float .f32], sig [.float .f64] [.float .f64]]
    funcs := [
      fn 2 [.int .i64, .float .f64] [
        .intConst .i64 0x8000000000000000, put 1,
        get 1, call 2, .intConst .i32 0xffffffff, call 1, put 2,
        get 2, call 0, get 0, .floatBinOp .f64 .sub, put 2,
        get 2, .floatConst .f64 0xfff0000000000001, .floatBinOp .f64 .copysign],
      fn 0 [] [.floatConst .f64 0, call 0],
      fn 1 [] [call 2, .floatConst .f32 0xff800001, .floatBinOp .f32 .max]]
    exports := [⟨"λ", .func ⟨Convert.idx 0⟩⟩, ⟨"", .func ⟨Convert.idx 0⟩⟩] }

private def exactCore (m : Wasm.Module) (p : Module Loc) : Option Bool := do
  let out ← (Pipeline.toOutput {} p).toOption
  let (core, _) ← (Bridge.toCoreModule out.payload).toOption
  return (Bridge.validateCore? out.payload).isSome && Bridge.moduleEq core m

private def check (m : Wasm.Module) : Option Bool := do
  let ast ← (Convert.decompile m).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseString text).toOption
  let q ← (parseBytes text.toUTF8).toOption
  let a ← exactCore m p
  let b ← exactCore m q
  return p == q && a && b

#guard (readFunc mixed 0).any (fun (xs, ws) => writes xs == [1, 2, 2] && ws.length == 4)
#guard (readFunc mixed 1).isSome && (readFunc mixed 2).isSome && (readFunc mixed 3).isNone
#guard check mixed == some true

private def single (code : List Wasm.Instr) : Wasm.Module :=
  { types := [sig [.int .i32] [.int .i32]], funcs := [fn 0 [] code] }

private def repeated := single
  ((List.replicate 20 [get 0, call 0, put 0]).flatten ++ [get 0, get 0, .intBinOp .i32 .rotl])

#guard (readFunc repeated 0).isSome && check repeated == some true

-- Definition zero calls import zero, whose signature differs from its own.
private def imported : Wasm.Module :=
  { types := [sig [.float .f64] [.int .i32], sig [] [.int .i32]]
    imports := [⟨"m", "f", .func ⟨Convert.idx 0⟩⟩]
    funcs := [fn 1 [] [.floatConst .f64 0, call 0]] }

#guard (Wasm.Validation.validate? imported).isSome && (readFunc imported 0).isSome

-- Both bodies are valid. The first nests a resumed call inside another
-- call, and the second ends with a store above a held result.
private def resumed := single [get 0, get 0, put 0, call 0, call 0]
private def trailing := single [get 0, get 0, put 0]

#guard (Wasm.Validation.validate? resumed).isSome && (readFunc resumed 0).isNone
#guard (Wasm.Validation.validate? trailing).isSome && (readFunc trailing 0).isNone
#guard (readFunc (single [get 0, call 1]) 0).isNone
#guard (readFunc (single [.intConst .i64 0, put 0, get 0]) 0).isNone
#guard (readFunc (single [.intConst .i64 0, call 0]) 0).isNone

#guard (readFunc { types := [sig [] []], funcs := [fn 0 [] []] } 0).isNone
#guard (readFunc { types := [sig [] [.int .i32, .int .i32]],
                   funcs := [fn 0 [] [.intConst .i32 0, .intConst .i32 1]] } 0).isNone

end
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests
