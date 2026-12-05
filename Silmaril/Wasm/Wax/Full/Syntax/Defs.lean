module

@[expose] public section

/-! # Wax abstract syntax (full layer)

The parsed abstract syntax of Wax, the Rust-like surface syntax for WebAssembly by
Jérôme Vouillon ([announcement](https://tarides.com/blog/2026-11-26-wax/),
[repository](https://github.com/ocsigen/wax)). This file transcribes **all** of the parsed AST
of the reference implementation at tag `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `src/lib-wax/ast.mli`: instructions, attributes, imports, data, module fields;
* the `Make_types` instance of `src/lib-wasm/ast.ml` that `ast.mli` includes (heap, value,
  function, storage, field, composite, sub and recursive types);
* `Wax_wasm.Ast.cond` (conditional-compilation conditions) and `Wax_wasm.Hints.t`
  (branch and compilation hints), which the Wax AST embeds.

It lives beside the fragment AST `Silmaril.Wasm.Wax` (namespace `Silmaril.Wasm.Wax.Full`),
which it does not change. `docs/projects/wasm-wax-full.md` lists every upstream constructor
next to its Lean name and the parser production that builds it.

Representation choices, all chosen so that nothing the parser produces is lost:

* Upstream `('desc, location) annotated` is `Located α`; a `location` is a pair of byte
  offsets into the source (`Lexing.position.pos_cnum` of `lexing_bytes_positions`). Line
  numbers are recomputable from the source and are not stored.
* An instruction is parameterized by its `info` like upstream `'info instr`: the parser
  produces `Instr Loc`; a typer may refill `info`.
* OCaml `array`s are `List`s. Literals keep their source text (`Int`, `Float`, data runs).
* Every upstream constructor and field is present, so the decompiler and renderer can use this
  AST too. That includes the decompiler's `expected : expectation` claim (always `unset` in
  parsed source) and the constructors only the typer or decompiler builds. Synthesized nodes
  are located at `Loc.dummy`.
* String-valued literals (string literals, import module names, condition strings) keep their
  raw bytes, and condition version components are OCaml `int`s.
-/

namespace Silmaril.Wasm.Wax.Full

/-! ## Locations -/

/-- `location`: a half-open byte range `[start, stop)` of the source. -/
structure Loc where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Wax_utils.Ast.dummy_loc`, the location of a synthesized node (the decompiler's `no_loc`).
Upstream uses `Lexing.dummy_pos` (offset `-1`); here it is the impossible span `[1, 0)`, which no
parsed node has (`isDummy`). -/
def Loc.dummy : Loc := ⟨1, 0⟩

/-- Whether a location is `Loc.dummy`-like: a synthesized node with no source span. -/
def Loc.isDummy (l : Loc) : Bool := l.stop < l.start

/-- `('desc, location) annotated`. -/
structure Located (α : Type) where
  desc : α
  loc : Loc
  deriving DecidableEq, BEq, Repr, Inhabited

/-- `no_loc`: a synthesized located node. -/
def Located.noLoc {α : Type} (desc : α) : Located α := ⟨desc, Loc.dummy⟩

/-- `ident`: an identifier with its source location. -/
abbrev Ident := Located String

/-- `label`. -/
abbrev Label := Ident

/-! ## Types (`Wax_wasm.Ast.Make_types` with `idx = alias = ident`) -/

/-- `heaptype`. `type_ x` is a use of a declared type, `exact x` is `&!x`. -/
inductive HeapType where
  | func | noFunc | exn | noExn | cont | noCont | extern | noExtern
  | any | eq | i31 | struct | array | none
  | type_ (idx : Ident)
  | exact (idx : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `reftype`: `&t`, `&?t`. -/
structure RefType where
  nullable : Bool
  typ : HeapType
  deriving DecidableEq, Repr, Inhabited

/-- `valtype`. `alias x` is a use of a value-type alias (`type t = v;`). -/
inductive ValType where
  | i32 | i64 | f32 | f64 | v128
  | ref (typ : RefType)
  | alias (name : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `functype`: optionally named, located parameters and results. -/
structure FuncType where
  params : List (Located (Option Ident × ValType))
  results : List ValType
  deriving DecidableEq, Repr, Inhabited

/-- `packedtype`. -/
inductive PackedType where
  | i8 | i16
  deriving DecidableEq, Repr, Inhabited

/-- `storagetype`. -/
inductive StorageType where
  | value (typ : ValType)
  | packed (typ : PackedType)
  deriving DecidableEq, Repr, Inhabited

/-- `fieldtype = storagetype muttype`. -/
structure FieldType where
  mutable : Bool
  typ : StorageType
  deriving DecidableEq, Repr, Inhabited

/-- `comptype`. A `struct` may start with the `..` splice sentinel (`spliceFieldName`). -/
inductive CompType where
  | func (typ : FuncType)
  | struct (fields : List (Located (Ident × FieldType)))
  | array (field : FieldType)
  | cont (idx : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `subtype`, with the custom-descriptors `descriptor`/`describes` clauses. -/
structure SubType where
  typ : CompType
  supertype : Option Ident
  final : Bool
  descriptor : Option Ident
  describes : Option Ident
  deriving DecidableEq, Repr, Inhabited

/-- `rectype`: the named members of a recursion group. -/
abbrev RecType := List (Located (Ident × SubType))

/-- `splice_field_name`: the reserved field name of a `..` splice (not a valid identifier). -/
def spliceFieldName : String := ".."

/-- `splice_field loc`: the `..` sentinel heading a struct definition; its type is a
placeholder (`i32`) that is never inspected. -/
def spliceField (loc : Loc) : Located (Ident × FieldType) :=
  ⟨(⟨spliceFieldName, loc⟩, { mutable := false, typ := .value .i32 }), loc⟩

/-- `is_splice_field`. -/
def isSpliceField (f : Located (Ident × FieldType)) : Bool :=
  f.desc.1.desc == spliceFieldName

/-- Address type of a memory or table: `` `I32 | `I64 ``. -/
inductive AddrType where
  | i32 | i64
  deriving DecidableEq, Repr, Inhabited

/-- Limits as parsed: `[min]` or `[min, max]`, both unsigned 64-bit. -/
abbrev Limits := UInt64 × Option UInt64

/-! ## Conditions and hints (`Wax_wasm.Ast.cond`, `Wax_wasm.Hints.t`) -/

/-- `cmp_op` of a condition. -/
inductive CmpOp where
  | eq | ne | lt | gt | le | ge
  deriving DecidableEq, Repr, Inhabited

/-- `cond`: a conditional-compilation condition (`#[if(...)]`). Version components are OCaml
native integers (`int_of_string`): 63-bit two's complement, so a hexadecimal component in
`[2^62, 2^63)` wraps to a negative value. String values are the literal's bytes. -/
inductive Cond where
  | var (name : Located String)
  | string (value : Located (List UInt8))
  | version (major minor patch : Int)
  | and (conds : List Cond)
  | or (conds : List Cond)
  | not (cond : Cond)
  | cmp (op : CmpOp) (lhs rhs : Cond)
  deriving BEq, Repr, Inhabited

/-- `'a hint`: a hint value and the span of the attribute it was written as. -/
structure Hint (α : Type) where
  value : α
  loc : Loc
  deriving DecidableEq, Repr, Inhabited

/-- `ident Hints.t`: the advisory `metadata.code.*` hints of an instruction.
`freq` is the wire byte (`0` never-opt, `127` always-opt, otherwise `1..64`);
`targets` pairs each likely callee with a whole percentage. -/
structure Hints where
  branch : Option (Hint Bool) := none
  freq : Option (Hint Nat) := none
  targets : Option (Hint (List (Ident × Nat))) := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Operators and small syntax classes -/

/-- `signage`. -/
inductive Signage where
  | signed | unsigned
  deriving DecidableEq, Repr, Inhabited

/-- `unop`: `-e`, `+e`, `!e`. -/
inductive UnOp where
  | neg | pos | not
  deriving DecidableEq, Repr, Inhabited

/-- `binop`. `div none` is `/`, `div (some s)` is `/s` or `/u`; likewise for comparisons. -/
inductive BinOp where
  | add | sub | mul
  | div (s : Option Signage)
  | rem (s : Signage)
  | and | or | xor | shl
  | shr (s : Signage)
  | eq | ne
  | lt (s : Option Signage)
  | gt (s : Option Signage)
  | le (s : Option Signage)
  | ge (s : Option Signage)
  deriving DecidableEq, Repr, Inhabited

/-- The four numeric types of a signed cast type: `` [ `I32 | `I64 | `F32 | `F64 ] ``. -/
inductive NumType where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr, Inhabited

/-- `casttype`: the target of `e as t`, or the `(e : t)` ascription. `signedtype` is one of the
twelve names `i32_s`, `i32_s_strict`, …, `f64_u` (`format_signed_type`). -/
inductive CastType where
  | valtype (typ : ValType)
  | functype (nullable : Bool) (sign : FuncType)
  | signedtype (typ : NumType) (signage : Signage) (strict : Bool)
  | ascribed (typ : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- `catch` clause of a `try … catch [ … ]` (`try_table`). -/
inductive Catch where
  | catch (tag : Ident) (label : Label)
  | catchRef (tag : Ident) (label : Label)
  | catchAll (label : Label)
  | catchAllRef (label : Label)
  deriving DecidableEq, Repr, Inhabited

/-- `on_clause` of a stack-switching handler list. -/
inductive OnClause where
  | onLabel (tag : Ident) (label : Label)
  | onSwitch (tag : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- `match_pattern`. -/
inductive MatchPattern where
  | matchCast (bind : Option Ident) (typ : RefType)
  | matchNull
  deriving DecidableEq, Repr, Inhabited

/-- `expectation`: what the producer of a node states about the type of the value it produces.
The parser always sets `unset`; the Wasm-to-Wax decompiler (`From_wasm`) records `recorded t`
from the opcode a node was decompiled from, or `contextual` when it deliberately makes no claim.
The typer's width check compares its inferred type against `recorded`. -/
inductive Expectation where
  | unset
  | contextual
  | recorded (typ : ValType)
  deriving DecidableEq, Repr, Inhabited

/-! ## Instructions -/

mutual

/-- `'info instr_desc`. Constructor names follow upstream; see the inventory in
`docs/projects/wasm-wax-full.md` for the surface syntax of each. -/
inductive InstrDesc (ι : Type) where
  | block (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
  | loop (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
  | while_ (label : Option Label) (cond : Instr ι) (step : Option (Instr ι))
      (block : Located (List (Instr ι)))
  | if_ (label : Option Label) (typ : FuncType) (cond : Instr ι)
      (ifBlock : Located (List (Instr ι))) (elseBlock : Option (Located (List (Instr ι))))
  | tryTable (label : Option Label) (typ : FuncType) (catches : List Catch)
      (block : Located (List (Instr ι)))
  /-- The deprecated legacy handler `try_legacy`. -/
  | try_ (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
      (catches : List (Ident × Located (List (Instr ι))))
      (catchAll : Option (Located (List (Instr ι))))
  /-- The structured `try { … } catch { tag => { … } … }`. -/
  | tryCatch (label : Option Label) (typ : FuncType) (block : Located (List (Instr ι)))
      (arms : List (TryCatchArm ι))
  | unreachable
  | nop
  | hole
  | null
  | get (x : Ident)
  /-- A qualified name `namespace::member`. -/
  | path (ns member : Ident)
  /-- `x = e` (`op = none`) or the compound `x op= e`. -/
  | set (x : Ident) (op : Option (Located BinOp)) (value : Instr ι)
  | tee (x : Ident) (value : Instr ι)
  | call (callee : Instr ι) (args : List (Instr ι))
  | tailCall (callee : Instr ι) (args : List (Instr ι))
  /-- A labelled call argument `name: e`. -/
  | labelled (name : Ident) (value : Instr ι)
  | char (c : Char)
  /-- A string literal, optionally prefixed `t#"…"` with an array type. -/
  | string (typ : Option Ident) (bytes : List UInt8)
  | int (text : String)
  | float (text : String)
  | cast (value : Instr ι) (typ : CastType)
  | castDesc (value : Instr ι) (nullable : Bool) (desc : Instr ι)
  | test (value : Instr ι) (typ : RefType)
  | nonNull (value : Instr ι)
  /-- A field value `none` is the punning shorthand `{x}` for `{x: x}`. -/
  | struct (typ : Option Ident) (fields : List (Ident × Option (Instr ι)))
  | structDefault (typ : Option Ident)
  | structDesc (desc : Instr ι) (fields : List (Ident × Option (Instr ι)))
  | structDefaultDesc (desc : Instr ι)
  | structGet (value : Instr ι) (field : Ident)
  | getDescriptor (value : Instr ι)
  | structSet (value : Instr ι) (field : Ident) (newValue : Instr ι)
  | array (typ : Option Ident) (init length : Instr ι)
  | arrayDefault (typ : Option Ident) (length : Instr ι)
  | arrayFixed (typ : Option Ident) (elems : List (Instr ι))
  | arraySegment (typ : Option Ident) (segment : Ident) (offset length : Instr ι)
  | arrayGet (array index : Instr ι)
  | arraySet (array index value : Instr ι)
  | binOp (op : Located BinOp) (lhs rhs : Instr ι)
  | unOp (op : Located UnOp) (arg : Instr ι)
  /-- `let` (and the anonymous discard `_ = e`, which is `let_ [(none, t)] (some e)`). -/
  | let_ (pats : List (Option Ident × Option ValType)) (init : Option (Instr ι))
  | br (label : Label) (value : Option (Instr ι))
  | brIf (label : Label) (cond : Instr ι)
  /-- `br_table [l₁, …, else d] e`: the default label is the last element. -/
  | brTable (labels : List Label) (index : Instr ι)
  | dispatch (index : Instr ι) (cases : List Label) (default : Label)
      (arms : List (Ident × Located (List (Instr ι))))
  | match_ (scrutinee : Instr ι) (arms : List (MatchPattern × Located (List (Instr ι))))
      (default : Located (List (Instr ι)))
  | brOnNull (label : Label) (value : Instr ι)
  | brOnNonNull (label : Label) (value : Instr ι)
  | brOnCast (label : Label) (typ : RefType) (value : Instr ι)
  | brOnCastFail (label : Label) (typ : RefType) (value : Instr ι)
  | brOnCastDescEq (label : Label) (nullable : Bool) (value desc : Instr ι)
  | brOnCastDescEqFail (label : Label) (nullable : Bool) (value desc : Instr ι)
  | throw (tag : Ident) (args : List (Instr ι))
  | throwRef (value : Instr ι)
  | contNew (typ : Ident) (value : Instr ι)
  | contBind (src dst : Ident) (args : List (Instr ι))
  | suspend (tag : Ident) (args : List (Instr ι))
  | resume (typ : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | resumeThrow (typ tag : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | resumeThrowRef (typ : Ident) (handlers : List OnClause) (args : List (Instr ι))
  | switch (typ tag : Ident) (args : List (Instr ι))
  /-- The postfix handler clause `e on [ … ]` as parsed (folded by the typer). -/
  | on (value : Instr ι) (handlers : List OnClause)
  | return_ (value : Option (Instr ι))
  | sequence (instrs : List (Instr ι))
  | select (cond ifTrue ifFalse : Instr ι)
  /-- A statement-level `#[if(c)] { … } #[else] { … }` group. -/
  | ifAnnotation (cond : Cond) (thenBody : Located (List (Instr ι)))
      (elseBody : Option (Located (List (Instr ι))))

/-- `'info instr`: a description, its `info` (the source location after parsing), its hints and
the decompiler's `expected` claim. -/
inductive Instr (ι : Type) where
  | mk (desc : InstrDesc ι) (info : ι) (hints : Hints) (expected : Expectation)

/-- `'info trycatch_arm`. `tag = none` is the trailing catch-all; `types` is empty as parsed. -/
inductive TryCatchArm (ι : Type) where
  | mk (tag : Option Ident) (ref : Bool) (types : List ValType) (body : Located (List (Instr ι)))

end

deriving instance Repr for InstrDesc, Instr, TryCatchArm
deriving instance BEq for InstrDesc, Instr, TryCatchArm

namespace Instr

/-- The instruction's description. -/
def desc {ι} : Instr ι → InstrDesc ι
  | .mk d _ _ _ => d

/-- The instruction's `info`. -/
def info {ι} : Instr ι → ι
  | .mk _ i _ _ => i

/-- The instruction's hints. -/
def hints {ι} : Instr ι → Hints
  | .mk _ _ h _ => h

/-- The instruction's `expected` claim (`unset` for parsed source). -/
def expected {ι} : Instr ι → Expectation
  | .mk _ _ _ e => e

/-- An instruction as the parser builds it (`with_loc`): no hints, `expected = unset`. -/
def ofDesc {ι} (desc : InstrDesc ι) (info : ι) : Instr ι := .mk desc info {} .unset

/-- `no_loc_instr`: a synthesized instruction with no source location and no hints. -/
def noLoc (desc : InstrDesc Loc) : Instr Loc := ofDesc desc Loc.dummy

end Instr

/-! ## Module fields -/

/-- `attribute`: `#[name]`, `#[name = e]`, optionally guarded `#[export = "f", if(c)]`. -/
structure Attribute where
  name : String
  value : Option (Instr Loc)
  guard : Option (Located Cond)
  span : Loc
  deriving BEq, Repr

/-- `import_kind`. -/
inductive ImportKind where
  | func (typ : Option Ident) (sign : Option FuncType) (exact : Bool)
  | global (mutable : Bool) (typ : ValType)
  | tag (typ : Option Ident) (sign : Option FuncType)
  | memory (addressType : AddrType) (limits : Option Limits) (pageSizeLog2 : Option Nat)
      (shared : Bool)
  | table (addressType : AddrType) (reftype : RefType) (limits : Option Limits)
  deriving DecidableEq, Repr, Inhabited

/-- `import_decl`. -/
structure ImportDecl where
  id : Ident
  kind : ImportKind
  attributes : List Attribute
  deriving BEq, Repr

/-- `V128.shape`. -/
inductive V128Shape where
  | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
  deriving DecidableEq, Repr, Inhabited

/-- `V128.t`: a lane group `shape(c₁, …)` with its components' source text. -/
structure V128 where
  shape : V128Shape
  components : List String
  deriving DecidableEq, Repr, Inhabited

/-- `data_elem`: one element of a data segment's contents. -/
inductive DataElem where
  | string (bytes : List UInt8)
  | run (typ : StorageType) (values : List (Located String))
  | v128 (values : List (Located V128))
  deriving DecidableEq, Repr, Inhabited

/-- `'info memdata`: a data segment declared inside a memory body. -/
structure MemData (ι : Type) where
  name : Option Ident
  offset : Instr ι
  init : List DataElem
  deriving BEq, Repr

/-- `'info datamode`. -/
inductive DataMode (ι : Type) where
  | passive
  | active (memory : Ident) (offset : Instr ι)
  deriving BEq, Repr

/-- `'info elemmode`. -/
inductive ElemMode (ι : Type) where
  | passive
  | active (table : Ident) (offset : Instr ι)
  deriving BEq, Repr

/-- `'info modulefield`. -/
inductive ModuleField (ι : Type) where
  | type_ (rec : RecType)
  | typeAlias (name : Ident) (typ : ValType)
  | func (name : Ident) (typ : Option Ident) (sign : Option FuncType)
      (body : Option Label × List (Instr ι)) (attributes : List Attribute)
  | global (name : Ident) (mutable : Bool) (typ : Option ValType) (init : Instr ι)
      (attributes : List Attribute)
  | tag (name : Ident) (typ : Option Ident) (sign : Option FuncType)
      (attributes : List Attribute)
  | memory (name : Ident) (addressType : AddrType) (limits : Option Limits)
      (pageSizeLog2 : Option Nat) (shared : Bool) (data : List (MemData ι))
      (attributes : List Attribute)
  | data (name : Option Ident) (mode : DataMode ι) (init : List DataElem)
      (attributes : List Attribute)
  | table (name : Ident) (addressType : AddrType) (reftype : RefType) (limits : Option Limits)
      (init : Option (Instr ι)) (attributes : List Attribute)
  | elem (name : Ident) (reftype : RefType) (mode : ElemMode ι) (init : List (Instr ι))
      (attributes : List Attribute)
  | import_ (module_ : Located (List UInt8)) (decl : Located ImportDecl)
  | importGroup (module_ : Located (List UInt8)) (decls : List (Located ImportDecl))
  /-- A module-level inner attribute `#![name = e]`. -/
  | moduleAnnotation (attributes : List Attribute)
  /-- A field-level `#[if(c)] { … } #[else] { … }` group. -/
  | conditional (cond : Cond) (thenFields : Located (List (Located (ModuleField ι))))
      (elseFields : Option (Located (List (Located (ModuleField ι)))))
  deriving BEq, Repr

/-- `'info module_`. The parser produces `Module Loc`. -/
abbrev Module (ι : Type) := List (Located (ModuleField ι))

end Silmaril.Wasm.Wax.Full
