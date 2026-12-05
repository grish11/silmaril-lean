module

import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
meta import Silmaril.Wasm.Wax.Full.Elab.GC.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

/-! # Tests of the gc lane, end to end

Each function is elaborated by the gc lane composed with the numeric and locals
lanes, then lowered, and the result is compared with the reference compiler
(`wax` v0.3.0, `-f wat`). The source is `tests/wax-full/gc/gc.wax`, the reference
output `gc.wat`; `unfold.py gc.wat` prints the unfolded lines compared here, and
`golden.sh` regenerates them from the release binary.

Until the shared dispatcher calls the gc lane (`Elab.Body`, `Lower.Body`), the
composition is local to this file (`dispatch`, `lowerD`). The gc lane is consulted
first, then its hooks: the signed-cast hook for `as i32_s`-style casts and the
reference-equality hook for `==`/`!=`. Everything else goes to the shared dispatcher.
Values reach the gc lane through parameters and literals, and leave it as function
results: a gc value nested under a construct of another lane (`let s = {…}`) needs
that lane to call back, which is the wiring's job.

The rejections are the reference compiler's rejections of the same functions (its
diagnostic is quoted), plus the constructs this lane reports as unimplemented.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.GC.Tests

meta section

open Target Elab Elab.GC

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def tref (n : String) (nullable := false) : ValType := .ref ⟨nullable, .type_ (id n)⟩
def aref (h : HeapType) (nullable := false) : ValType := .ref ⟨nullable, h⟩

/-! ## The declared types of `gc.wax` -/

def fld (n : String) (mutable : Bool) (t : StorageType) : Located (Ident × FieldType) :=
  ⟨(id n, ⟨mutable, t⟩), l⟩
def def1 (n : String) (t : CompType) (super : Option String := none) (final := true) : RecType :=
  [⟨(id n, ⟨t, super.map id, final, none, none⟩), l⟩]

def recs : List RecType := [
  def1 "point" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32)]) none false,
  def1 "point3" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32),
    fld "z" false (.value .i64)]) (some "point"),
  def1 "bytes" (.array ⟨true, .packed .i8⟩),
  def1 "ints" (.array ⟨true, .value .i32⟩),
  def1 "cell" (.struct [fld "v" true (.packed .i16), fld "r" false (.value (tref "point" true))])]

def types : TypeTable := TypeTable.ofRecTypes recs

def G : GCEnv := { types }

def info : TypeInfo := { structFields := fun n => (types.structFields? n).map (·.map (·.1.desc)) }

/-! ## The local composition -/

partial def dispatch (i : Instr Loc) : ElabM TypedInstr := do
  match ← Elab.GC.elab? G dispatch i with
  | some t => return t
  | none => match i.desc with
    | .cast v (.signedtype t s strict) => do
      let v' ← dispatch v
      match ← signedCastRef? G i.info (← single v') t with
      | some c => return node i (.cast v' (.signedtype t s strict)) #[c]
      | none => fail i.info "numeric lane"
    | .binOp op a b => do
      match op.desc with
      | .eq | .ne =>
        let a' ← dispatch a
        let b' ← dispatch b
        match ← Elab.GC.refEq? G op.loc (← single a') (← single b') with
        | some c => return node i (.binOp op a' b') #[c]
        | none => elabInstr i
      | _ => elabInstr i
    | _ => elabInstr i

def elabFn (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc)) :
    ElabM (List TypedInstr) := withScope do
  for (n, t) in params do bindLocal n (← fresh (.valtype (← resolveValType l t))) l
  let mut out := []
  for (i, k) in body.zipIdx do
    -- The last statement is in checking position against a single result.
    let i' ← match results, k + 1 == body.length with
      | [r], true => match elabChecked? G dispatch ⟨r, none⟩ i with
        | some m => m
        | none => dispatch i
      | _, _ => dispatch i
    out := out ++ [i']
  let stack := out.foldl (fun acc j => acc ++ j.info.cells) #[]
  unless stack.size == results.length do fail l "result count"
  for (c, r) in stack.toList.zip results do checkSub G l c ⟨r, none⟩
  return out

partial def lowerD (i : TypedInstr) : LowerM (List TInstr) := do
  match ← Lower.GC.lower? lowerD i with
  | some code => return code
  | none => match Lower.GC.lowerSignedCast? lowerD i with
    | some m => m
    | none => match i.desc with
      | .binOp op a b => do
        match Lower.GC.refEq? op.desc (← operandType a) (← lowerD a) (← lowerD b) with
        | some code => return code
        | none => lowerInstr i
      | _ => lowerInstr i

/-! ## Rendering, as `unfold.py` prints -/

def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showHeap (h : Target.HeapType TIdx) : String :=
  match h with
  | .type x | .exact x => showIdx x
  | h => h.keyword.getD "?"
def showRef (r : Target.RefType TIdx) : String :=
  "(ref " ++ (if r.nullable then "null " else "") ++ showHeap r.typ ++ ")"
def sg : Target.Signage → String | .signed => "_s" | .unsigned => "_u"
def showI : TInstr → String
  | .localGet x => "local.get " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .refNull h => "ref.null " ++ showHeap h
  | .refAsNonNull => "ref.as_non_null" | .refEq => "ref.eq" | .refIsNull => "ref.is_null"
  | .refTest r => "ref.test " ++ showRef r | .refCast r => "ref.cast " ++ showRef r
  | .structNew t => "struct.new " ++ showIdx t
  | .structNewDefault t => "struct.new_default " ++ showIdx t
  | .structGet s t f => "struct.get" ++ (s.map sg).getD "" ++ " " ++ showIdx t ++ " " ++ showIdx f
  | .structSet t f => "struct.set " ++ showIdx t ++ " " ++ showIdx f
  | .arrayNew t => "array.new " ++ showIdx t
  | .arrayNewDefault t => "array.new_default " ++ showIdx t
  | .arrayNewFixed t n => s!"array.new_fixed {showIdx t} {n}"
  | .arrayGet s t => "array.get" ++ (s.map sg).getD "" ++ " " ++ showIdx t
  | .arraySet t => "array.set " ++ showIdx t
  | .refI31 => "ref.i31" | .i31Get s => "i31.get" ++ sg s
  | .i32WrapI64 => "i32.wrap_i64" | .i64ExtendI32 s => "i64.extend_i32" ++ sg s
  | .externConvertAny => "extern.convert_any" | .anyConvertExtern => "any.convert_extern"
  | .unOp (.i32 .eqz) => "i32.eqz"
  | _ => "?"

/-- Elaborate and lower one function; render its body as `unfold.py` does. -/
def compile (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (env : ModuleEnv := {}) : String :=
  match Elab.run env (elabFn params results body) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    let st0 : LState := params.foldl (fun s (n, _) =>
      let (w, ns) := s.ns.add n; { s with ns, locals := (n, w) :: s.locals }) {}
    match ((typed.mapM lowerD).run ⟨store, info⟩).run st0 with
    | .ok (code, _) => "; ".intercalate (code.flatten.map showI)
    | .error m => "lower error: " ++ m

def rejects (params : List (String × ValType)) (results : List ValType) (body : List (Instr Loc))
    (msg : String) : Bool :=
  compile params results body == "elab error: " ++ msg

/-! ## Allocation and access -/

#guard compile [("a", .i32), ("b", .i32)] [tref "point"]
    [e (.struct (some (id "point")) [(id "x", some (get "a")), (id "y", some (get "b"))])] ==
  "local.get $a; local.get $b; struct.new $point"
-- The name is inferred from the field set (only `point3` has `x`, `y`, `z`); `{x}` is a pun.
#guard compile [("x", .i32), ("z", .i64)] [tref "point3"]
    [e (.struct none [(id "x", none), (id "y", some (int "2")), (id "z", none)])] ==
  "local.get $x; i32.const 2; local.get $z; struct.new $point3"
#guard compile [] [tref "cell"] [e (.structDefault (some (id "cell")))] ==
  "struct.new_default $cell"
#guard compile [("p", tref "point")] [.i32] [e (.structGet (get "p") (id "x"))] ==
  "local.get $p; struct.get $point $x"
#guard compile [("p", tref "point"), ("v", .i32)] [] [e (.structSet (get "p") (id "y") (get "v"))] ==
  "local.get $p; local.get $v; struct.set $point $y"
-- Packed fields: read only under a signed cast.
#guard compile [("c", tref "cell")] [.i32]
    [e (.cast (e (.structGet (get "c") (id "v"))) (.signedtype .i32 .signed false))] ==
  "local.get $c; struct.get_s $cell $v"
#guard compile [("c", tref "cell")] [.i64]
    [e (.cast (e (.structGet (get "c") (id "v"))) (.signedtype .i64 .unsigned false))] ==
  "local.get $c; struct.get_u $cell $v; i64.extend_i32_u"
#guard compile [("n", .i32)] [tref "ints"] [e (.array (some (id "ints")) (int "7") (get "n"))] ==
  "i32.const 7; local.get $n; array.new $ints"
#guard compile [("n", .i32)] [tref "bytes"] [e (.arrayDefault (some (id "bytes")) (get "n"))] ==
  "local.get $n; array.new_default $bytes"
#guard compile [("a", .i32)] [tref "ints"] [e (.arrayFixed (some (id "ints")) [get "a", int "2", int "3"])] ==
  "local.get $a; i32.const 2; i32.const 3; array.new_fixed $ints 3"
#guard compile [("a", tref "ints"), ("i", .i32)] [.i32] [e (.arrayGet (get "a") (get "i"))] ==
  "local.get $a; local.get $i; array.get $ints"
#guard compile [("a", tref "bytes"), ("i", .i32)] [.i32]
    [e (.cast (e (.arrayGet (get "a") (get "i"))) (.signedtype .i32 .unsigned false))] ==
  "local.get $a; local.get $i; array.get_u $bytes"
#guard compile [("a", tref "ints"), ("i", .i32), ("v", .i32)] []
    [e (.arraySet (get "a") (get "i") (get "v"))] ==
  "local.get $a; local.get $i; local.get $v; array.set $ints"
-- A nested construction takes its name from the field type, and so may omit it.
#guard compile [] [tref "cell"] [e (.struct (some (id "cell"))
    [(id "v", some (int "3")), (id "r", some (e (.struct (some (id "point"))
      [(id "x", some (int "1")), (id "y", some (int "2"))])))])] ==
  "i32.const 3; i32.const 1; i32.const 2; struct.new $point; struct.new $cell"
#guard compile [] [tref "cell"] [e (.struct (some (id "cell"))
    [(id "v", some (int "3")), (id "r", some (e (.struct none
      [(id "x", some (int "1")), (id "y", some (int "2"))])))])] ==
  "i32.const 3; i32.const 1; i32.const 2; struct.new $point; struct.new $cell"

/-! ## Casts, tests, nullability -/

#guard compile [("p", tref "point")] [tref "point3"] [e (.cast (get "p") (.valtype (tref "point3")))] ==
  "local.get $p; ref.cast (ref $point3)"
#guard compile [("p", tref "point" true)] [tref "point3" true]
    [e (.cast (get "p") (.valtype (tref "point3" true)))] ==
  "local.get $p; ref.cast (ref null $point3)"
-- Subsumption is free; an explicit upcast is still a `ref.cast`.
#guard compile [("p", tref "point3")] [tref "point"] [get "p"] == "local.get $p"
#guard compile [("p", tref "point3")] [aref .any] [e (.cast (get "p") (.valtype (aref .any)))] ==
  "local.get $p; ref.cast (ref any)"
#guard compile [("p", tref "point" true)] [.i32] [e (.test (get "p") ⟨false, .type_ (id "point3")⟩)] ==
  "local.get $p; ref.test (ref $point3)"
#guard compile [("p", tref "point" true)] [tref "point"] [e (.nonNull (get "p"))] ==
  "local.get $p; ref.as_non_null"
#guard compile [] [tref "point" true] [e .null] == "ref.null $point"
#guard compile [] [tref "point" true] [e (.cast (e .null) (.valtype (tref "point" true)))] ==
  "ref.null $point"
#guard compile [] [tref "point"] [e (.cast (e .null) (.valtype (tref "point")))] ==
  "ref.null $point; ref.cast (ref $point)"
#guard compile [("a", tref "point" true)] [.i32] [e (.unOp ⟨.not, l⟩ (get "a"))] ==
  "local.get $a; ref.is_null"

/-! ## Reference equality -/

def cmp (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)

#guard compile [("a", tref "point" true), ("b", tref "point" true)] [.i32] [cmp .eq (get "a") (get "b")] ==
  "local.get $a; local.get $b; ref.eq"
#guard compile [("a", tref "point" true), ("b", tref "point" true)] [.i32] [cmp .ne (get "a") (get "b")] ==
  "local.get $a; local.get $b; ref.eq; i32.eqz"
#guard compile [("a", tref "point" true)] [.i32] [cmp .eq (get "a") (e .null)] ==
  "local.get $a; ref.null none; ref.eq"

/-! ## `i31` and the `any`/`extern` conversions -/

def cast (v : Instr Loc) (t : ValType) : Instr Loc := e (.cast v (.valtype t))
def scast (v : Instr Loc) (t : NumType) (s : Signage) : Instr Loc := e (.cast v (.signedtype t s false))

#guard compile [("i", .i32)] [aref .i31] [cast (get "i") (aref .i31)] == "local.get $i; ref.i31"
#guard compile [("i", .i64)] [aref .i31] [cast (get "i") (aref .i31)] ==
  "local.get $i; i32.wrap_i64; ref.i31"
#guard compile [("r", aref .i31)] [.i32] [scast (get "r") .i32 .signed] == "local.get $r; i31.get_s"
#guard compile [("r", aref .any)] [.i32] [scast (get "r") .i32 .unsigned] ==
  "local.get $r; ref.cast (ref i31); i31.get_u"
#guard compile [("r", aref .any)] [.i64] [scast (get "r") .i64 .signed] ==
  "local.get $r; ref.cast (ref i31); i31.get_s; i64.extend_i32_s"
#guard compile [("r", aref .any)] [aref .extern] [cast (get "r") (aref .extern)] ==
  "local.get $r; extern.convert_any"
#guard compile [("i", .i32)] [aref .extern] [cast (get "i") (aref .extern)] ==
  "local.get $i; ref.i31; extern.convert_any"
#guard compile [("e", aref .extern true)] [aref .any true] [cast (get "e") (aref .any true)] ==
  "local.get $e; any.convert_extern"
#guard compile [("e", aref .extern true)] [aref .any] [cast (get "e") (aref .any)] ==
  "local.get $e; any.convert_extern; ref.cast (ref any)"
#guard compile [("e", aref .extern)] [tref "point"] [cast (get "e") (tref "point")] ==
  "local.get $e; any.convert_extern; ref.cast (ref $point)"
#guard compile [] [aref .i31] [cast (int "5") (aref .i31)] == "i32.const 5; ref.i31"

/-! ## Casts to an alias

A cast to an alias of a reference type is the gc lane's, lowered at the resolved type;
a cast to an alias of a numeric type is left to the numeric lane, with the state
untouched. -/

def aliasEnv : ModuleEnv := { aliases := [("pr", tref "point"), ("num", .i32)] }
#guard compile [("p", tref "point3")] [tref "point"] [cast (get "p") (.alias (id "pr"))] aliasEnv ==
  "local.get $p; ref.cast (ref $point)"
#guard (Elab.run aliasEnv (do
    bindLocal "x" (← fresh (.valtype ⟨.i64, none⟩)) l
    let before := (← (MonadState.get : ElabM State)).store.nodes.size
    let r ← Elab.GC.elab? G dispatch (cast (get "x") (.alias (id "num")))
    return (r.isNone, (← (MonadState.get : ElabM State)).store.nodes.size == before))).toOption.map (·.1) == some (true, true)

/-! ## Rejections

The reference compiler rejects each of these (its message after `--`). -/

-- There is no field named 'z'.
#guard rejects [("p", tref "point")] [.i32] [e (.structGet (get "p") (id "z"))] "there is no field named `z`"
-- This field is immutable and cannot be assigned.
#guard rejects [("p", tref "point")] [] [e (.structSet (get "p") (id "x") (int "1"))] "the field `x` is immutable"
-- There is no field named 'y'.
#guard rejects [] [tref "point"] [e (.struct (some (id "point")) [(id "x", some (int "1"))])] "missing field `y`"
-- This structure provides 3 field(s) but 2 was/were expected.
#guard rejects [] [tref "point"] [e (.struct (some (id "point"))
    [(id "x", some (int "1")), (id "y", some (int "2")), (id "z", some (int "3"))])]
  "the struct provides 3 fields, its type has 2"
-- This type has no default value for all its fields (`r` is a non-null reference in upstream's
-- test; here `cell.r` is nullable, so a struct with a non-null field is declared on the fly).
#guard (Elab.run {} (do
    let T := TypeTable.ofRecTypes [def1 "nn" (.struct [fld "r" false (.value (tref "nn"))])]
    let _ ← (construct? { types := T } dispatch none (e (.structDefault (some (id "nn"))))).getD (fail l "not claimed")
    pure ())).toOption.isNone
-- (type mismatch, no message) a supertype is not a subtype, and nullable is not non-null.
#guard rejects [("p", tref "point")] [tref "point3"] [get "p"] "type mismatch"
#guard rejects [("p", tref "point" true)] [tref "point"] [get "p"] "type mismatch"
-- This expression has type 'null' but is expected to have type '&point'.
#guard rejects [] [tref "point"] [e .null] "type mismatch"
-- This expression has type 'i16' but is expected to have type 'i32'.
#guard rejects [("c", tref "cell")] [.i32] [e (.structGet (get "c") (id "v"))] "type mismatch"
-- This value of type '&point' cannot be cast to the target type.
#guard rejects [("p", tref "point")] [aref .func] [cast (get "p") (aref .func)]
  "this value cannot be cast to the target type"
-- This value of type 'f32' cannot be cast to the target type.
#guard rejects [("x", .f32)] [aref .i31] [cast (get "x") (aref .i31)] "this value cannot be cast to the target type"
-- (type mismatch) a test is within the operand's hierarchy.
#guard rejects [("p", tref "point")] [.i32] [e (.test (get "p") ⟨false, .func⟩)] "type mismatch"
-- Expected reference.
#guard rejects [("x", .i32)] [tref "point"] [e (.nonNull (get "x"))] "expected a reference"
-- (mismatch) `ref.eq` needs `eqref`s: `extern` is not one, and a number is not a reference.
#guard rejects [("a", aref .extern), ("b", aref .extern)] [.i32] [cmp .eq (get "a") (get "b")]
  "operand types do not match the operator"
#guard rejects [("a", tref "point"), ("b", .i32)] [.i32] [cmp .eq (get "a") (get "b")]
  "operand types do not match the operator"
-- This expression has type 'i64' but is expected to have type 'i32'.
#guard rejects [("a", tref "ints"), ("i", .i64)] [.i32] [e (.arrayGet (get "a") (get "i"))] "type mismatch"
-- Expected array type. / Expected struct.
#guard rejects [("p", tref "point")] [.i32] [e (.arrayGet (get "p") (int "0"))] "expected an array"
#guard rejects [("a", tref "ints")] [.i32] [e (.structGet (get "a") (id "x"))] "expected a struct"
-- The type 'nosuch' is not bound.
#guard rejects [("p", tref "point")] [tref "point"] [cast (get "p") (tref "nosuch")] "the type `nosuch` is not bound"
#guard rejects [] [tref "point"] [e (.struct (some (id "nosuch")) [(id "x", some (int "1"))])]
  "the type `nosuch` is not bound"
-- This expression has type 'float' but is expected to have type 'i32'.
#guard rejects [] [tref "ints"] [e (.array (some (id "ints")) (e (.float "1.5")) (int "3"))] "type mismatch"
-- An immutable array.
#guard (Elab.run {} (do
    let T := TypeTable.ofRecTypes [def1 "ro" (.array ⟨false, .value .i32⟩)]
    bindLocal "a" (← fresh (.valtype ⟨tref "ro", none⟩)) l
    let _ ← Elab.GC.elab? { types := T } dispatch (e (.arraySet (get "a") (int "0") (int "1")))
    pure ())).toOption.isNone

/-- With several struct types sharing a field set, the expected type picks one (upstream
accepts `fn f() -> &point { {x: 1, y: 2}; }` with an `other = {x, y}` declared). -/
def typesAmbiguous : TypeTable := TypeTable.ofRecTypes (recs ++
  [def1 "other" (.struct [fld "x" false (.value .i32), fld "y" true (.value .i32)])])
def xy : Instr Loc := e (.struct none [(id "x", some (int "1")), (id "y", some (int "2"))])
#guard (Elab.run {} (do
    let c ← (construct? { types := typesAmbiguous } dispatch (some ⟨tref "point", none⟩) xy).getD (fail l "not claimed")
    getT ((← single c))) |>.toOption.map (·.1)) ==
  some (.valtype ⟨tref "point", none⟩)
-- Without an expected type the same literal is ambiguous; with one type only it is not.
#guard (Elab.run {} ((construct? { types := typesAmbiguous } dispatch none xy).getD (fail l "not claimed"))).toOption.isNone
#guard (Elab.run {} ((construct? G dispatch none xy).getD (fail l "not claimed"))).toOption.isSome

/-! ## Unimplemented constructs are reported, not accepted -/

#guard rejects [("e", aref .func)] [aref .func]
    [e (.cast (get "e") (.functype false ⟨[], []⟩))]
  "not elaborated yet: a cast to an inline function type needs a synthesized type (module lane)"
#guard rejects [] [] [e (.structDefaultDesc (get "d"))]
  "not elaborated yet: custom descriptors (gc lane, not implemented)"
#guard rejects [] [] [e (.arraySegment (some (id "ints")) (id "d") (int "0") (int "1"))]
  "not elaborated yet: array segments and strings need the module lane's segment tables"

/-! ## Iso-recursive type equality

`a` and `b` below are distinct names for one type, so upstream accepts `&a` where `&b`
is expected; `c` differs in mutability. Self-recursive `l1`, `l2` are equal too. -/

def eqTypes : TypeTable := TypeTable.ofRecTypes [
  def1 "a" (.struct [fld "x" false (.value .i32)]),
  def1 "b" (.struct [fld "x" false (.value .i32)]),
  def1 "c" (.struct [fld "x" true (.value .i32)]),
  def1 "l1" (.struct [fld "next" false (.value (tref "l1" true))]),
  def1 "l2" (.struct [fld "next" false (.value (tref "l2" true))]),
  def1 "w1" (.struct [fld "p" false (.value (tref "a"))]),
  def1 "w2" (.struct [fld "p" false (.value (tref "b"))]),
  def1 "w3" (.struct [fld "p" false (.value (tref "c"))])]

#guard eqTypes.equiv "a" "b" && !eqTypes.equiv "a" "c"
#guard eqTypes.equiv "l1" "l2" && !eqTypes.equiv "l1" "a"
#guard eqTypes.equiv "w1" "w2" && !eqTypes.equiv "w1" "w3"
#guard eqTypes.refSub ⟨false, .type_ (id "a")⟩ ⟨true, .type_ (id "b")⟩
#guard eqTypes.heapSub (.type_ (id "a")) .struct && !eqTypes.heapSub (.type_ (id "a")) .array
#guard eqTypes.heapSub .none (.type_ (id "a")) && !eqTypes.heapSub .noFunc (.type_ (id "a"))
-- Declared subtyping is transitive along the chain, and `exact` is invariant.
#guard types.heapSub (.type_ (id "point3")) (.type_ (id "point"))
#guard !types.heapSub (.type_ (id "point")) (.type_ (id "point3"))
#guard types.heapSub (.exact (id "point3")) (.type_ (id "point"))
#guard !types.heapSub (.exact (id "point3")) (.exact (id "point"))
#guard !types.heapSub (.type_ (id "point3")) (.exact (id "point3"))

end

end Silmaril.Wasm.Wax.Full.Lower.GC.Tests
