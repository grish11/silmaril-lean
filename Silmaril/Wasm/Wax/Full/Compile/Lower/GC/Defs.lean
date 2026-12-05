module

public import Silmaril.Wasm.Wax.Full.Elab.Typed.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs

@[expose] public section

/-! # Lowering the gc lane

`instruction` of `src/lib-conversion/to_wasm.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for what `Elab.GC` elaborates.
Each construct has one fixed instruction pattern, operands first:

| Wax | Wasm |
| --- | --- |
| `null` at `&?h` | `ref.null h` (`none` when nothing settled the type) |
| `null as &h` / `&?h` | `ref.null h; ref.cast (ref h)` / `ref.null h` |
| `e!` | `ref.as_non_null` |
| `e is r` | `ref.test r` |
| `e as r`, same hierarchy | `ref.cast r` (even an upcast: upstream keeps the written cast) |
| `e as &extern`, `e` in `any` | `extern.convert_any` |
| `e as &?any`, `e` in `extern` | `any.convert_extern` |
| `e as &any` (`e` nullable) or any other `any` type | `any.convert_extern; ref.cast r` |
| `i32 as &i31`, `i64 as &i31` | `ref.i31`, `i32.wrap_i64; ref.i31` |
| `i32/i64 as &extern` | as `&i31`, then `extern.convert_any` |
| `(e : t)` | `e` alone |
| `r as i32_s`, `r as i64_s` | `ref.cast (ref i31)` unless `r` is an `i31`; `i31.get_s`; `i64.extend_i32_s` |
| `s.f as i32_s` (packed) | `struct.get_s`; `i64.extend_i32_s` for `i64_s` |
| `{t \| …}`, `{t \| ..}` | `struct.new t` with the fields in declaration order, `struct.new_default t` |
| `[t \| v; n]`, `[t \| ..; n]`, `[t \| e₁, …, eₖ]` | `array.new t`, `array.new_default t`, `array.new_fixed t k` |
| `s.f`, `s.f = v`, `a[i]`, `a[i] = v` | `struct.get t f`, `struct.set t f`, `array.get t`, `array.set t` |
| `a == b`, `a != b` on references | `ref.eq`, `ref.eq; i32.eqz` |

The type immediate of an access is the operand's declared type name
(`expr_type_name`), and an omitted construction name is the result's. A punned field
`{x}` is lowered as `x`.

The functions are generic in the lowering monad: they need only to read the typing and
to fail. The dispatcher (`Lower.Body`) passes itself as `recur`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.GC

open Target Elab

variable {m : Type → Type} [Monad m] [MonadReaderOf Typing m] [MonadExceptOf String m]

/-- The dispatcher, for operands. -/
abbrev LRecur (m : Type → Type) := TypedInstr → m (List TInstr)

def signage : Full.Signage → Target.Signage
  | .signed => .signed
  | .unsigned => .unsigned

/-- `expr_type_name`: the declared type a reference operand points to. -/
def typeName (i : TypedInstr) : m Ident := do
  match (← read).valType? i with
  | some (.ref ⟨_, .type_ x⟩) | some (.ref ⟨_, .exact x⟩) => pure x
  | _ => throw "the operand of a struct or array access has no declared type"

/-- The declared type of a construction: written, or its result's. -/
def constructed (name : Option Ident) (i : TypedInstr) : m Ident :=
  match name with
  | some n => pure n
  | none => typeName i

/-- Two Wax heap types that differ at most in the source locations of their names. -/
def sameHeap : HeapType → HeapType → Prop
  | .type_ x, .type_ y | .exact x, .exact y => x.desc = y.desc
  | a, b => a = b

/-- Whether a heap type is in the `extern` hierarchy. -/
def externHeap : HeapType → Bool
  | .extern | .noExtern => true
  | _ => false

/-- Whether a heap type is below `any` (abstract or declared). -/
def anyHeap : HeapType → Bool
  | .any | .eq | .i31 | .struct | .array | .none | .type_ _ | .exact _ => true
  | _ => false

/-- `default_cast` for a reference target `r`: the instructions after the operand's,
from the operand type `inTy`. -/
def castTo (remap : String → String) (inTy : ValType) (r : RefType) : Option (List TInstr) :=
  let cast : TInstr := .refCast (refType remap r)
  match inTy, r.typ with
  | .i32, .i31 => some [.refI31]
  | .i64, .i31 => some [.i32WrapI64, .refI31]
  | .i32, .extern => some [.refI31, .externConvertAny]
  | .i64, .extern => some [.i32WrapI64, .refI31, .externConvertAny]
  | .ref s, .extern => if anyHeap s.typ then some [.externConvertAny] else some [cast]
  | .ref s, .any =>
    if externHeap s.typ then
      some (if s.nullable && !r.nullable then [.anyConvertExtern, cast] else [.anyConvertExtern])
    else some [cast]
  | .ref s, h =>
    if externHeap s.typ && anyHeap h then some [.anyConvertExtern, cast] else some [cast]
  | _, _ => none

/-- `default_cast` and its `null` special case, at the reference type the typer
resolved the target to (a cast to an alias is a cast to that type). -/
def lowerCast (recur : LRecur m) (i v : TypedInstr) : m (List TInstr) := do
  let t ← read
  let r ← match t.valType? i with
    | some (.ref r) => pure r
    | _ => throw "a reference cast without a reference type"
  match v.desc with
  | .null =>
    let null : TInstr := .refNull (heapType t.info.remap r.typ)
    return if r.nullable then [null] else [null, .refCast (refType t.info.remap r)]
  | _ =>
    let code ← recur v
    match t.valType? v with
    | none => return code
    | some inTy => match castTo t.info.remap inTy r with
      | some tail => return code ++ tail
      | none => throw "no instruction for this reference cast"

/-- The constructs whose ownership is decided by their syntax alone. -/
def claim? (recur : LRecur m) (i : TypedInstr) : Option (m (List TInstr)) :=
  match i.desc with
  | .null => some do
    let t ← read
    match t.valType? i with
    | some (.ref r) => return [.refNull (heapType t.info.remap r.typ)]
    | _ => return [.refNull .none]
  | .nonNull v => some do return (← recur v) ++ [.refAsNonNull]
  | .test v rt => some do return (← recur v) ++ [.refTest (refType (← read).info.remap rt)]
  | .cast v (.ascribed _) => match v.desc with
    | .select .. => none
    | _ => some (recur v)
  | .cast v (.valtype (.ref _)) => some (lowerCast recur i v)
  | .struct ty fields => some do
    let t ← read
    let name ← constructed ty i
    let some order := t.info.structFields (t.info.remap name.desc)
      | throw s!"no field names for the struct type `{name.desc}`"
    let code ← order.mapM fun f => do
      match fields.find? (·.1.desc == f) with
      | some (_, some e) => recur e
      | some (n, none) => recur (.mk (.get n) ⟨#[], n.loc⟩ {})
      | none => throw s!"missing field `{f}`"
    return code.flatten ++ [.structNew (index t.info.remap name)]
  | .structDefault ty => some do
    return [.structNewDefault (index (← read).info.remap (← constructed ty i))]
  | .array ty v n => some do
    let name ← constructed ty i
    return (← recur v) ++ (← recur n) ++ [.arrayNew (index (← read).info.remap name)]
  | .arrayDefault ty n => some do
    let name ← constructed ty i
    return (← recur n) ++ [.arrayNewDefault (index (← read).info.remap name)]
  | .arrayFixed ty es => some do
    let name ← constructed ty i
    let code ← es.mapM recur
    return code.flatten ++ [.arrayNewFixed (index (← read).info.remap name) es.length]
  | .structGet v f => some do
    let remap := (← read).info.remap
    return (← recur v) ++ [.structGet none (index remap (← typeName v)) (index remap f)]
  | .structSet v f x => some do
    let remap := (← read).info.remap
    let name ← typeName v
    return (← recur v) ++ (← recur x) ++ [.structSet (index remap name) (index remap f)]
  | .arrayGet a ix => some do
    let name ← typeName a
    return (← recur a) ++ (← recur ix) ++ [.arrayGet none (index (← read).info.remap name)]
  | .arraySet a ix x => some do
    let name ← typeName a
    return (← recur a) ++ (← recur ix) ++ (← recur x) ++ [.arraySet (index (← read).info.remap name)]
  | _ => none

/-- Lower a gc construct; `none` for an instruction the lane does not own, including a
cast to an alias of a numeric type. -/
def lower? (recur : LRecur m) (i : TypedInstr) : m (Option (List TInstr)) := do
  match claim? recur i with
  | some k => return some (← k)
  | none => match i.desc with
    | .cast v (.valtype (.alias _)) =>
      match (← read).valType? i with
      | some (.ref _) => return some (← lowerCast recur i v)
      | _ => return none
    | _ => return none

/-- A signed cast whose operand is a packed read or a reference (`Elab.GC.signedCastRef?`
typed it); `none` otherwise, for the numeric lane. -/
def lowerSignedCast? (recur : LRecur m) (i : TypedInstr) : Option (m (List TInstr)) :=
  match i.desc with
  | .cast v (.signedtype t s _) =>
    let widen : List TInstr := match t with | .i64 => [.i64ExtendI32 (signage s)] | _ => []
    let packed (t : Typing) := match t.inferred? v with
      | some .int8 | some .int16 => true
      | _ => false
    some do
      let ty ← read
      match v.desc, packed ty, ty.valType? v with
      | .structGet o f, true, _ =>
        let name ← typeName o
        return (← recur o) ++
          [.structGet (some (signage s)) (index ty.info.remap name) (index ty.info.remap f)] ++ widen
      | .arrayGet a ix, true, _ =>
        let name ← typeName a
        return (← recur a) ++ (← recur ix) ++ [.arrayGet (some (signage s)) (index ty.info.remap name)] ++ widen
      | _, _, some (.ref r) =>
        let toI31 : List TInstr := match r.typ with
          | .i31 => []
          | _ => [.refCast ⟨false, .i31⟩]
        return (← recur v) ++ toI31 ++ [.i31Get (signage s)] ++ widen
      | _, _, _ => throw "not lowered here: a numeric signed conversion (numeric lane)"
  | _ => none

/-- `==`/`!=` with a reference left operand: `ref.eq`, negated for `!=` (there is no
`ref.ne`). `none` for a numeric operand. -/
def refEq? (op : BinOp) (operand : ValType) (ca cb : List TInstr) : Option (List TInstr) :=
  match operand, op with
  | .ref _, .eq => some (ca ++ cb ++ [.refEq])
  | .ref _, .ne => some (ca ++ cb ++ [.refEq, .unOp (.i32 .eqz)])
  | _, _ => none

end Silmaril.Wasm.Wax.Full.Lower.GC
