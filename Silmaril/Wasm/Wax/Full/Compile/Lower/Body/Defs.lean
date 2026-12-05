module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Namespace.Defs

@[expose] public section

/-! # Lowering typed bodies: the numeric and locals lanes

`instruction` of `src/lib-conversion/to_wasm.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for the constructs the elaborator
handles (`Elab.Body`), and the function field (`Func` in `module_`). The output is the
text instance's flat instruction list. Upstream's `Folded` wrapper is only a WAT layout
device, so the operands come first and the operator last.

* A literal becomes a constant of its typed width, its text kept. `-literal` becomes one
  negative constant when the negation fits (`neg_int_const_fits`). Otherwise `-e` on an
  integer is `0 - e`.
* `binop` picks the instruction from the left operand's type. With no type (dead code)
  it falls back to `i32`, as upstream does.
* `!e` is `eqz` on an integer and `ref.is_null` on a reference.
* Locals are allocated by a per-function `Namespace` in upstream's order:
  - a single-binding `let` reserves its name before lowering the initializer, but
    brings the name into scope only after it;
  - a multi-binding `let` stores its values in reverse;
  - parameters are named first.
* Control: blocks keep their Wax labels, and a branch to the function body's label is
  written as a depth (`label`/`push`). An omitted block type is the typer's inferred
  results (`blocktype`). `while` lowers as `lower_while`, with a fresh `loop`/`loopN`
  label. `?:` is an untyped `select` for numeric and vector results and a typed one
  otherwise.
* A `char` becomes `i32.const` with its code point. Upstream keeps a WAT-only `Char`
  node, which the text spelling does not have; the two resolve to the same binary.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- The lowering state of one function. -/
structure LState where
  ns : Namespace := .make
  /-- Wax local name to its Wasm name, innermost first. -/
  locals : List (String × String) := []
  /-- Allocated locals, most recent first (`allocated_locals`). -/
  allocated : List (Option String × TValType) := []
  /-- `ret.return`: the function body's label and its depth from the current point. A
  branch to it is written as a depth, since the body has no `block`. -/
  retLabel : Option (String × Nat) := none
  /-- `ret.labels`: the enclosing labels, innermost first. -/
  labels : List String := []
  deriving Inhabited

abbrev LowerM := ReaderT Typing (StateT LState (Except String))

def allocLocal (name : String) (t : TValType) : LowerM String :=
  modifyGet fun s =>
    let (w, ns) := s.ns.add name
    (w, { s with ns, allocated := (some w, t) :: s.allocated })

def bindName (name w : String) : LowerM Unit :=
  modify fun s => { s with locals := (name, w) :: s.locals }

/-- `binop`: the instruction for an operator at an operand type. -/
def binop (op : BinOp) (t : ValType) : Except String TInstr :=
  let int (is64 : Bool) (o : IntBinOp) : TInstr := .binOp (if is64 then .i64 o else .i32 o)
  let flt (is64 : Bool) (o : FloatBinOp) : TInstr := .binOp (if is64 then .f64 o else .f32 o)
  let sg : Full.Signage → Target.Signage | .signed => .signed | .unsigned => .unsigned
  match t with
  | .i32 | .i64 =>
    let w := t == .i64
    match op with
    | .add => .ok (int w .add) | .sub => .ok (int w .sub) | .mul => .ok (int w .mul)
    | .div (some s) => .ok (int w (.div (sg s))) | .rem s => .ok (int w (.rem (sg s)))
    | .and => .ok (int w .and) | .or => .ok (int w .or) | .xor => .ok (int w .xor)
    | .shl => .ok (int w .shl) | .shr s => .ok (int w (.shr (sg s)))
    | .eq => .ok (int w .eq) | .ne => .ok (int w .ne)
    | .lt (some s) => .ok (int w (.lt (sg s))) | .gt (some s) => .ok (int w (.gt (sg s)))
    | .le (some s) => .ok (int w (.le (sg s))) | .ge (some s) => .ok (int w (.ge (sg s)))
    | _ => .error "no integer instruction for this operator"
  | .f32 | .f64 =>
    let w := t == .f64
    match op with
    | .add => .ok (flt w .add) | .sub => .ok (flt w .sub) | .mul => .ok (flt w .mul)
    | .div none => .ok (flt w .div) | .eq => .ok (flt w .eq) | .ne => .ok (flt w .ne)
    | .lt none => .ok (flt w .lt) | .gt none => .ok (flt w .gt)
    | .le none => .ok (flt w .le) | .ge none => .ok (flt w .ge)
    | _ => .error "no float instruction for this operator"
  | _ => .error "no numeric instruction at a non-numeric type"

/-- A constant of a numeric type with its literal text. -/
def const (t : ValType) (lit : String) : Except String TInstr :=
  match t with
  | .i32 => .ok (.const (.i32 lit)) | .i64 => .ok (.const (.i64 lit))
  | .f32 => .ok (.const (.f32 lit)) | .f64 => .ok (.const (.f64 lit))
  | _ => .error "a literal at a non-numeric type"

/-- `neg_int_const_fits`: `-n` is representable in `bits` bits. -/
def negFits (bits : Nat) (s : String) : Bool :=
  match Literal.int64? s with
  | some v => v ≤ 2 ^ (bits - 1)
  | none => false

def liftE {α : Type} (e : Except String α) : LowerM α :=
  match e with
  | .ok a => pure a
  | .error m => throw m

/-- The value type of a one-value node, defaulting dead code to `i32` (upstream's
fallback for an operand with no type). -/
def operandType (i : TypedInstr) : LowerM ValType := do
  match (← read).valType? i with
  | some t => pure t
  | none => pure .i32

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

/-- `label`: a branch target, as a depth for the function body's label. -/
def labelIdx (l : Label) : LowerM TIdx := do
  match (← get).retLabel with
  | some (r, d) => if r == l.desc then pure (.num d) else pure (.id l.desc)
  | none => pure (.id l.desc)

/-- `push`: enter a construct with an optional label. -/
def pushLabel (l : Option String) : LowerM Unit :=
  modify fun s =>
    { s with
      retLabel := match s.retLabel, l with
        | some (r, _), some l' => if r == l' then none else some (r, (s.retLabel.map (·.2)).getD 0 + 1)
        | some (r, d), none => some (r, d + 1)
        | none, _ => none
      labels := match l with | some l => l :: s.labels | none => s.labels }

/-- Run `k` inside a construct: labels and the local scope are restored afterwards
(allocated locals stay). -/
def inside {α : Type} (l : Option String) (k : LowerM α) : LowerM α := do
  let saved ← get
  pushLabel l
  let r ← k
  modify fun s => { s with retLabel := saved.retLabel, labels := saved.labels, locals := saved.locals }
  return r

/-- The block type of a construct: the declared one, else the results the typer
inferred (`blocktype`: none, one value type, or an inline type use). -/
def blockTypeOf (typ : FuncType) (i : TypedInstr) : LowerM (Option (BlockType Spelling.text)) := do
  let t ← read
  if !typ.params.isEmpty || !typ.results.isEmpty then return blockType t.info.remap typ
  let rs := (t.types i.info).toList
  if rs.any (·.isNone) then throw "a block result has no type"
  let rs := rs.filterMap id |>.map Typing.unpack
  match rs with
  | [] => return none
  | [r] => return some (.valType (valType t.info.remap r))
  | _ => return some (.typeUse (none, some ⟨#[], (rs.map (valType t.info.remap)).toArray⟩))

/-- `labels_in_list`: every label defined in some instructions. -/
partial def labelsIn (is : List TypedInstr) : List String :=
  is.flatMap fun i =>
    let own (l : Option Label) := (l.map (·.desc)).toList
    match i.desc with
    | .block l _ b | .loop l _ b => own l ++ labelsIn b.desc
    | .if_ l _ c t e => own l ++ labelsIn [c] ++ labelsIn t.desc ++ ((e.map (labelsIn ·.desc)).getD [])
    | .while_ l c st b => own l ++ labelsIn [c] ++ labelsIn st.toList ++ labelsIn b.desc
    | .tryTable l _ _ b => own l ++ labelsIn b.desc
    | .sequence is => labelsIn is
    | .binOp _ a b => labelsIn [a, b]
    | .unOp _ a | .cast a _ | .set _ _ a | .tee _ a | .brIf _ a => labelsIn [a]
    | .let_ _ (some a) | .br _ (some a) | .return_ (some a) => labelsIn [a]
    | .select a b c => labelsIn [a, b, c]
    | _ => []

/-- `fresh_loop_label`: `loop`, `loop2`, … avoiding the enclosing labels and `avoid`. -/
def freshLoopLabel (avoid : List String) : LowerM String := do
  let used := (← get).labels ++ avoid
  let rec pick : Nat → Nat → String
    | 0, _ => "loop"
    | n + 1, k => let c := if k == 1 then "loop" else s!"loop{k}"
      if used.contains c then pick n (k + 1) else c
  return pick (used.length + 1) 1

partial def lowerInstr (i : TypedInstr) : LowerM (List TInstr) := do
  let t ← read
  match i.desc with
  | .int s | .float s => return [← liftE (const (← operandType i) s)]
  | .char c => return [.const (.i32 (toString c.toNat))]
  | .nop => return [.nop]
  | .binOp op a b => do
    let ca ← lowerInstr a
    let cb ← lowerInstr b
    let ty ← operandType a
    return ca ++ cb ++ [← liftE (binop op.desc ty)]
  | .unOp op a => do
    let ty ← operandType a
    match op.desc, a.desc with
    | .neg, .int n | .neg, .float n =>
      let fits := match ty with | .i32 => negFits 32 n | .i64 => negFits 64 n | _ => true
      if fits then return [← liftE (const ty ("-" ++ n))]
      else negGeneral ty (← lowerInstr a)
    | .neg, _ => negGeneral ty (← lowerInstr a)
    | .pos, _ => lowerInstr a
    | .not, _ =>
      let ca ← lowerInstr a
      match ty with
      | .i32 => return ca ++ [.unOp (.i32 .eqz)]
      | .i64 => return ca ++ [.unOp (.i64 .eqz)]
      | .ref _ => return ca ++ [.refIsNull]
      | _ => throw "`!` on a non-integer, non-reference value"
  | .get x =>
    match (← get).locals.lookup x.desc with
    | some w => return [.localGet (.id w)]
    | none => return [.globalGet (index t.info.remap x)]
  | .set x op v => do
    let cv ← lowerInstr v
    let (store, load) : TInstr × TInstr := match (← get).locals.lookup x.desc with
      | some w => (.localSet (.id w), .localGet (.id w))
      | none => (.globalSet (index t.info.remap x), .globalGet (index t.info.remap x))
    match op with
    | none => return cv ++ [store]
    | some o => return [load] ++ cv ++ [← liftE (binop o.desc (← operandType v)), store]
  | .tee x v => do
    let cv ← lowerInstr v
    match (← get).locals.lookup x.desc with
    | some w => return cv ++ [.localTee (.id w)]
    | none => throw "tee of a non-local"
  | .let_ pats none => do
    for (n, ty) in pats.reverse do
      match n, ty with
      | some n, some ty => do
        let w ← allocLocal n.desc (valType t.info.remap ty)
        bindName n.desc w
      | _, _ => pure ()
    return []
  | .let_ [(n, ty)] (some v) => do
    let ty := ty.getD .i32
    match n with
    | some n =>
      let w ← allocLocal n.desc (valType t.info.remap ty)
      let cv ← lowerInstr v
      bindName n.desc w
      return cv ++ [.localSet (.id w)]
    | none => return (← lowerInstr v) ++ [.drop]
  | .let_ pats (some v) => do
    let cv ← lowerInstr v
    let mut stores := []
    for (n, ty) in pats.reverse do
      match n with
      | some n =>
        let w ← allocLocal n.desc (valType t.info.remap (ty.getD .i32))
        bindName n.desc w
        stores := stores ++ [(Instr.localSet (.id w) : TInstr)]
      | none => stores := stores ++ [(Instr.drop : TInstr)]
    return cv ++ stores
  | .cast v (.ascribed _) => lowerInstr v
  | .cast v typ => do
    -- `(e as i32) as i64_s` with `e : i64` is `i64.extend32_s` (no other spelling).
    match v.desc, typ with
    | .cast inner (.valtype .i32), .signedtype .i64 .signed _ =>
      if t.valType? inner == some .i64 then
        return (← lowerInstr inner) ++ [.unOp (.i64 (.extendS .w32))]
      else defaultCast v typ
    | _, _ => defaultCast v typ
  | .sequence is => return (← is.mapM lowerInstr).flatten
  -- Calls lane and numeric method intrinsics.
  | .call f args | .tailCall f args => do
    let tail := match i.desc with | .tailCall .. => true | _ => false
    match f.desc with
    | .get x => do
      let code := (← args.mapM lowerInstr).flatten
      let fi := index t.info.remap x
      return code ++ [if tail then .returnCall fi else .call fi]
    | .structGet recv meth => do
      let rc ← lowerInstr recv
      let ac := (← args.mapM lowerInstr).flatten
      let ty ← operandType recv
      let some op := methodInstr meth.desc ty
        | throw s!"no instruction for `{meth.desc}` at this type"
      return rc ++ ac ++ [op]
    | _ => throw "calls through references are lowered by the gc lane"
  -- Control lane.
  | .unreachable => return [.unreachable]
  | .return_ v => return (← (v.toList.mapM lowerInstr)).flatten ++ [.return]
  | .br l v => return (← (v.toList.mapM lowerInstr)).flatten ++ [.br (← labelIdx l)]
  | .brIf l c => return (← lowerInstr c) ++ [.brIf (← labelIdx l)]
  | .select c a b => do
    let code := (← lowerInstr a) ++ (← lowerInstr b) ++ (← lowerInstr c)
    let typ := match t.valType? i with
      | none | some .i32 | some .i64 | some .f32 | some .f64 | some .v128 => none
      | some r => some [valType t.info.remap r]
    return code ++ [.select typ]
  | .block l typ body => do
    let bt ← blockTypeOf typ i
    let code ← inside (l.map (·.desc)) (lowerSeq body.desc)
    return [.block (l.map (·.desc)) bt code]
  | .loop l typ body => do
    let bt ← blockTypeOf typ i
    let code ← inside (l.map (·.desc)) (lowerSeq body.desc)
    return [.loop (l.map (·.desc)) bt code]
  | .if_ l typ c th el => do
    let bt ← blockTypeOf typ i
    let cc ← lowerInstr c
    let tc ← inside (l.map (·.desc)) (lowerSeq th.desc)
    let ec ← match el with
      | some e => inside (l.map (·.desc)) (lowerSeq e.desc)
      | none => pure []
    return cc ++ [.if (l.map (·.desc)) bt tc ec]
  | .while_ l c step body => do
    -- `lower_while`: `'L: loop { if C { B; S; br 'L } }`, or with both a label and a
    -- continue-expression `'fresh: loop { if C { 'L: do { B } S; br 'fresh } }`.
    let avoid := (l.map (·.desc)).toList ++ labelsIn ([c] ++ step.toList ++ body.desc)
    let fresh ← freshLoopLabel avoid
    match step, l with
    | some st, some bl => do
      inside (some fresh) do
        let cc ← lowerInstr c
        let inner ← inside none do
          let b ← inside (some bl.desc) (lowerSeq body.desc)
          let sc ← lowerInstr st
          return [(Instr.block (some bl.desc) none b : TInstr)] ++ sc ++ [.br (.id fresh)]
        return [.loop (some fresh) none (cc ++ [.if none none inner []])]
    | _, _ => do
      let ll := (l.map (·.desc)).getD fresh
      inside (some ll) do
        let cc ← lowerInstr c
        let inner ← inside none do
          let b ← lowerSeq body.desc
          let sc ← (step.toList.mapM lowerInstr)
          return b ++ sc.flatten ++ [.br (.id ll)]
        return [.loop (some ll) none (cc ++ [.if none none inner []])]
  | _ => throw "not lowered yet: the instruction's lane is not implemented"
where
  lowerSeq (is : List TypedInstr) : LowerM (List TInstr) := do
    return (← is.mapM lowerInstr).flatten
  /-- `default_cast`, numeric part: the conversion instruction from the operand's type
  to the target; the identity emits nothing. -/
  defaultCast (v : TypedInstr) (typ : CastType) : LowerM (List TInstr) := do
    let t ← read
    let code ← lowerInstr v
    match t.valType? i, t.valType? v with
    | none, _ | _, none => return code
    | some res, some inTy =>
      let sg : Full.Signage → Target.Signage | .signed => .signed | .unsigned => .unsigned
      let fk : ValType → Option FloatKind | .f32 => some .f32 | .f64 => some .f64 | _ => none
      let ik : ValType → Option IntKind | .i32 => some .i32 | .i64 => some .i64 | _ => none
      let instr : Option TInstr ← match typ with
        | .signedtype n s strict =>
          match inTy, n with
          | .i32, .i64 => pure (some (.i64ExtendI32 (sg s)))
          | src, .i32 | src, .i64 =>
            match fk src with
            | some f =>
              let op : IntUnOp := if strict then .trunc f (sg s) else .truncSat f (sg s)
              pure (some (.unOp (if n == .i32 then .i32 op else .i64 op)))
            | none => throw "no conversion for this signed cast"
          | src, .f32 | src, .f64 =>
            match ik src with
            | some k =>
              let op : FloatUnOp := .convert k (sg s)
              pure (some (.unOp (if n == .f32 then .f32 op else .f64 op)))
            | none => throw "no conversion for this signed cast"
        | _ =>
          match inTy, res with
          | .i64, .i32 => pure (some .i32WrapI64)
          | .f64, .f32 => pure (some .f32DemoteF64)
          | .f32, .f64 => pure (some .f64PromoteF32)
          | a, b => if a == b then pure none else throw "no conversion for this cast"
      return code ++ instr.toList
  negGeneral (ty : ValType) (ca : List TInstr) : LowerM (List TInstr) :=
    match ty with
    | .i32 => return [.const (.i32 "0")] ++ ca ++ [.binOp (.i32 .sub)]
    | .i64 => return [.const (.i64 "0")] ++ ca ++ [.binOp (.i64 .sub)]
    | .f32 => return ca ++ [.unOp (.f32 .neg)]
    | .f64 => return ca ++ [.unOp (.f64 .neg)]
    | _ => throw "`-` on a non-numeric value"

/-- `Func` of `module_`: name the parameters, lower the body, declare the allocated
locals in allocation order. -/
def lowerFunc (t : Typing) (name : Ident) (typ : Option Ident) (sign : Option FuncType)
    (body : List TypedInstr) (attrs : List Attribute) (label : Option Label := none) :
    Except String Text.ModuleField := do
  let params := (sign.map (·.params)).getD []
  let st0 : LState := params.foldl (fun s p => match p.desc.1 with
    | some id => let (w, ns) := s.ns.add id.desc; { s with ns, locals := (id.desc, w) :: s.locals }
    | none => s) { retLabel := label.map (·.desc, 0), labels := (label.map (·.desc)).toList }
  let (code, st) ← ((body.mapM lowerInstr).run t).run st0
  let tu : TTypeUse := (typ.map (index t.info.remap), sign.map (funcType t.info.remap))
  return .func (some name.desc) tu st.allocated.reverse code.flatten
    (← exports name.desc attrs) (compilationPriority attrs)

end Silmaril.Wasm.Wax.Full.Lower
