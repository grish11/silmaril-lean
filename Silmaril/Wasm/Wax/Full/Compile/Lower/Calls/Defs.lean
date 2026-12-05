module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # The calls lane of the lowering

This lane lowers:
* direct calls to `call`, and tail calls to `return_call`;
* the numeric method intrinsics, to their instructions at the receiver's type.

It is the lowering counterpart of `Elab.Calls`, and owns exactly the calls that
elaboration accepted. Other calls (through references, memory and SIMD methods) are
declined.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Calls

open Target Elab Lower

/-- The instruction of a numeric method intrinsic at its receiver's type. -/
def methodInstr (m : String) (ty : ValType) : Option TInstr :=
  let iu (o : IntUnOp) : Option TInstr := match ty with
    | .i32 => some (.unOp (.i32 o)) | .i64 => some (.unOp (.i64 o)) | _ => none
  let fu (o : FloatUnOp) : Option TInstr := match ty with
    | .f32 => some (.unOp (.f32 o)) | .f64 => some (.unOp (.f64 o)) | _ => none
  let ib (o : IntBinOp) : Option TInstr := match ty with
    | .i32 => some (.binOp (.i32 o)) | .i64 => some (.binOp (.i64 o)) | _ => none
  let fb (o : FloatBinOp) : Option TInstr := match ty with
    | .f32 => some (.binOp (.f32 o)) | .f64 => some (.binOp (.f64 o)) | _ => none
  match m, ty with
  | "clz", _ => iu .clz | "ctz", _ => iu .ctz | "popcnt", _ => iu .popcnt
  | "extend8_s", _ => iu (.extendS .w8) | "extend16_s", _ => iu (.extendS .w16)
  | "abs", _ => fu .abs | "ceil", _ => fu .ceil | "floor", _ => fu .floor
  | "trunc", _ => fu .trunc | "nearest", _ => fu .nearest | "sqrt", _ => fu .sqrt
  | "to_bits", .f32 => some (.unOp (.i32 .reinterpret))
  | "to_bits", .f64 => some (.unOp (.i64 .reinterpret))
  | "from_bits", .i32 => some (.unOp (.f32 .reinterpret))
  | "from_bits", .i64 => some (.unOp (.f64 .reinterpret))
  | "rotl", _ => ib .rotl | "rotr", _ => ib .rotr
  | "min", _ => fb .min | "max", _ => fb .max | "copysign", _ => fb .copySign
  | _, _ => none


def numericMethods : List String :=
  ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor", "trunc",
   "nearest", "sqrt", "to_bits", "from_bits", "rotl", "rotr", "min", "max", "copysign"]

/-- Whether the calls lane owns a call: a direct call to a function (not a local) or a
numeric method. -/
def owns (i : TypedInstr) : LowerM Bool := do
  match i.desc with
  | .call f _ | .tailCall f _ =>
    match f.desc with
    | .get x => return ((← get).locals.lookup x.desc).isNone
    | .structGet _ m => return numericMethods.contains m.desc
    | _ => return false
  | _ => return false

def lowerOwned (h : LowerHooks) (i : TypedInstr) : LowerM (List TInstr) := do
  let t ← read
  match i.desc with
  | .call f args | .tailCall f args => do
    let tail := match i.desc with | .tailCall .. => true | _ => false
    match f.desc with
    | .get x => do
      let code := (← args.mapM h.lowerInstr).flatten
      let fi := index t.info.remap x
      return code ++ [if tail then .returnCall fi else .call fi]
    | .structGet recv meth => do
      let rc ← h.lowerInstr recv
      let ac := (← args.mapM h.lowerInstr).flatten
      let ty ← operandType recv
      let some op := methodInstr meth.desc ty
        | throw s!"no instruction for `{meth.desc}` at this type"
      return rc ++ ac ++ [op]
    | _ => throw "calls through references are lowered by the gc lane"
  | _ => throw "not a call"

def lane : LowerLane :=
  ⟨"calls", fun h i => do if ← owns i then some <$> lowerOwned h i else pure none⟩

end Silmaril.Wasm.Wax.Full.Lower.Calls
