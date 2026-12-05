module

public import Silmaril.Wasm.Wax.Full.Elab.Env.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Types.Defs

@[expose] public section

/-! # The gc lane: references, structs, arrays, casts

The typing rules of `src/lib-wax/typing.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for garbage-collected data:

| Construct | Upstream | Here |
| --- | --- | --- |
| `null` | `instruction`, `Null` | `elab?` |
| `e!` | `instruction`, `NonNull` | `elab?` |
| `e is &t` | `type_cast`, `Test` | `elab?` |
| `e as &t`, `(e : t)` | `type_cast`, `cast` | `elab?` |
| `e as i32_s` on a packed read or a reference | `signed_cast` | `signedCastRef?` (hook) |
| `{t \| f: e, …}`, `{t \| ..}`, `[t \| e; n]`, `[t \| ..; n]`, `[t \| e, …]` | `check_instruction` | `elab?`, `elabChecked?` |
| `e.f`, `e.f = v`, `a[i]`, `a[i] = v` | `type_aggregate_access` | `elab?` |
| `a == b`, `a != b` on references | `type_arith` | `refEq?` (hook) |
| subsumption | `subtype` | `checkSub` |

The lane is open-recursive: every entry point takes the dispatcher (`Recur`) used
for the operands, so it does not depend on the dispatcher (`Elab.Body`) and the
dispatcher can call it. `elab?` answers `none` for an instruction the lane does
not own.

Deliberate differences from upstream:
* The first error aborts (as in the other lanes); upstream reports and recovers.
* Declared types are compared by name up to iso-recursive equivalence
  (`TypeTable.equiv`), not through interned ids. Both decide the same relation on
  the declared types.

Not handled here (each is reported, never accepted):
* custom descriptors (`castDesc`, `structDesc`, `structDefaultDesc`, `getDescriptor`);
* casts to an inline function type `&fn(…)` (they need a synthesized type, which the
  module lane mints) and continuation ascriptions `e as &k` (handlers lane);
* `arraySegment` (it needs the element and data segment tables of the module lane)
  and string literals;
* the array methods `length()`, `fill`, `copy`, `init_*` (calls lane syntax);
* table receivers `tab[i]` (the memory lane, which the dispatcher consults first);
* the branching casts `br_on_cast*` (they need the control lane's label typing).
-/

namespace Silmaril.Wasm.Wax.Full.Elab.GC

/-- What the gc lane reads beyond `ModuleEnv`. -/
structure GCEnv where
  types : TypeTable := []
  /-- The `custom-descriptors` feature: allocations are typed with an exact reference. -/
  customDescriptors : Bool := false
  deriving Inhabited

/-- The dispatcher, for operands. -/
abbrev Recur := Instr Loc → ElabM TypedInstr

def vt (t : ValType) : InferredType := .valtype ⟨t, none⟩
def ref (nullable : Bool) (h : HeapType) : ValType := .ref ⟨nullable, h⟩

/-- The single value of an expression. -/
def single (i : TypedInstr) : ElabM Cell :=
  match i.info.cells.toList with
  | [c] => pure c
  | _ => fail i.info.loc "expected one value"

/-- A typed node for the source instruction `i`. -/
def node (i : Instr Loc) (d : InstrDesc Annot) (cells : Array Cell) : TypedInstr :=
  .mk d ⟨cells, i.info⟩ i.hints

/-- `subtype` without the block-inference (`collecting`) bookkeeping, which belongs to
the control lane: a value of cell `c` is accepted at `expected`. A flexible literal,
`null`, or an unknown value is settled at the expected type. -/
def checkSub (G : GCEnv) (loc : Loc) (c : Cell) (expected : IValType) : ElabM Unit := do
  let settle : ElabM Bool := do setT c (.valtype expected); pure true
  let ok ← match ← getT c, expected.typ with
    | .valtype t, e => pure (G.types.valSub t.typ e)
    | .number, .i32 | .number, .i64 | .number, .f32 | .number, .f64
    | .int, .i32 | .int, .i64 | .float, .f32 | .float, .f64
    | .largeInt, .i64 | .largeInt, .f32 | .largeInt, .f64 => settle
    | .null, .ref r => if r.nullable then settle else pure false
    | .unknown, _ => settle
    | .unknownRef, .ref _ => settle
    | .error, _ | .collecting _, _ => pure true
    | _, _ => pure false
  unless ok do fail loc "type mismatch"

/-- Every type a written reference type names is declared. -/
def checkHeap (G : GCEnv) (h : HeapType) : ElabM Unit :=
  match h with
  | .type_ x | .exact x =>
    if (G.types.lookup x.desc).isSome then pure () else fail x.loc s!"the type `{x.desc}` is not bound"
  | _ => pure ()

/-- A declared field's value type, packed fields read as `i32` (`unpack_type`). -/
def fieldValType (f : FieldType) (loc : Loc) : ElabM IValType :=
  match f.typ with
  | .value v => resolveValType loc v
  | .packed _ => pure ⟨.i32, none⟩

/-- `field_read_type`: a packed field reads as `int8`/`int16`, which only a signed cast
consumes. -/
def fieldReadType (f : FieldType) (loc : Loc) : ElabM Cell := do
  match f.typ with
  | .value v => fresh (.valtype (← resolveValType loc v))
  | .packed .i8 => fresh .int8
  | .packed .i16 => fresh .int16

/-- `exact_named_type`: the declared type an expected reference type names. -/
def expectedName : Option IValType → Option Ident
  | some ⟨.ref ⟨_, .type_ x⟩, _⟩ | some ⟨.ref ⟨_, .exact x⟩, _⟩ => some x
  | _ => none

/-- The declared type a reference value points to (`Type`/`Exact`), its kind checked. -/
def receiver (G : GCEnv) (loc : Loc) (c : Cell) (k : Kind) (what : String) : ElabM String := do
  match ← getT c with
  | .valtype ⟨.ref ⟨_, .type_ x⟩, _⟩ | .valtype ⟨.ref ⟨_, .exact x⟩, _⟩ =>
    if G.types.isKind k x.desc then pure x.desc else fail loc s!"expected {what}"
  | .unknown | .unknownRef | .error => fail loc "the type of this operand is unknown"
  | _ => fail loc s!"expected {what}"

/-- `construction_result`: the reference an allocation of `name` yields, checked
against the expectation. -/
def constructionResult (G : GCEnv) (loc : Loc) (name : Ident) (expected : Option IValType) :
    ElabM Cell := do
  let c ← fresh (vt (ref false (if G.customDescriptors then .exact name else .type_ name)))
  if let some e := expected then checkSub G loc c e
  return c

/-- The construction's type name: written, else from the expectation. -/
def resolveName (name : Option Ident) (expected : Option IValType) (loc : Loc) (what : String) :
    ElabM Ident :=
  match name <|> expectedName expected with
  | some n => pure n
  | none => fail loc s!"cannot infer the {what} type; write it"

def lookupStruct (G : GCEnv) (n : Ident) : ElabM (List (Ident × FieldType)) := do
  match G.types.lookup n.desc with
  | none => fail n.loc s!"the type `{n.desc}` is not bound"
  | some _ => match G.types.structFields? n.desc with
    | some fs =>
      if fs.any (·.1.desc == spliceFieldName) then fail n.loc "a `..` splice reached the gc lane unexpanded"
      else pure fs
    | none => fail n.loc "expected a struct type"

def lookupArray (G : GCEnv) (n : Ident) : ElabM FieldType := do
  match G.types.lookup n.desc with
  | none => fail n.loc s!"the type `{n.desc}` is not bound"
  | some _ => match G.types.arrayField? n.desc with
    | some f => pure f
    | none => fail n.loc "expected an array type"

mutual

/-- Elaborate `i` where a value of type `e` is expected (`typed_check`): a construction
takes its type name from `e`; anything else is elaborated and then checked. -/
partial def checked (G : GCEnv) (recur : Recur) (e : IValType) (i : Instr Loc) : ElabM TypedInstr := do
  match construct? G recur (some e) i with
  | some m => m
  | none =>
    let i' ← recur i
    checkSub G i.info (← single i') e
    return i'

/-- The allocations, in synthesis (`expected = none`) or checking position. -/
partial def construct? (G : GCEnv) (recur : Recur) (expected : Option IValType) (i : Instr Loc) :
    Option (ElabM TypedInstr) :=
  let loc := i.info
  match i.desc with
  | .struct ty fields => some do
    let byFields := (G.types.structByFields (fields.map (·.1.desc))).map (⟨·, loc⟩ : String → Ident)
    let name ← match ty <|> byFields <|> expectedName expected with
      | some n => pure n
      | none => fail loc "cannot infer the struct type; write it"
    let decl ← lookupStruct G name
    if fields.length > decl.length then
      fail loc s!"the struct provides {fields.length} fields, its type has {decl.length}"
    let mut out := #[]
    for (fname, fty) in decl do
      match fields.find? (·.1.desc == fname.desc) with
      | none => fail loc s!"missing field `{fname.desc}`"
      | some (n, w) =>
        let v' ← checked G recur (← fieldValType fty loc) (w.getD (.mk (.get n) n.loc {}))
        out := out.push (n, w.map fun _ => v')
    return node i (.struct ty out.toList) #[← constructionResult G loc name expected]
  | .structDefault ty => some do
    let name ← resolveName ty expected loc "struct"
    let decl ← lookupStruct G name
    unless decl.all (fieldHasDefault ·.2) do fail name.loc "a field of this type has no default value"
    return node i (.structDefault ty) #[← constructionResult G loc name expected]
  | .array ty init len => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let init' ← checked G recur (← fieldValType f loc) init
    let len' ← recur len
    checkSub G len.info (← single len') ⟨.i32, none⟩
    return node i (.array ty init' len') #[← constructionResult G loc name expected]
  | .arrayDefault ty len => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let len' ← recur len
    checkSub G len.info (← single len') ⟨.i32, none⟩
    unless fieldHasDefault f do fail name.loc "the element type has no default value"
    return node i (.arrayDefault ty len') #[← constructionResult G loc name expected]
  | .arrayFixed ty elems => some do
    let name ← resolveName ty expected loc "array"
    let f ← lookupArray G name
    let et ← fieldValType f loc
    let elems' ← elems.mapM (checked G recur et)
    return node i (.arrayFixed ty elems') #[← constructionResult G loc name expected]
  | _ => none

end

/-- `cast` for a reference target: whether a value of cell `c` can be cast to `r`,
settling a flexible operand (a literal boxed as `i31`, a `null`). -/
def castable (G : GCEnv) (c : Cell) (r : RefType) : ElabM Bool := do
  let boxes := match r.typ with | .i31 | .extern => true | _ => false
  let top := G.types.topHeap r.typ
  match ← getT c with
  | .number | .int => if boxes then do setT c (vt .i32); pure true else pure false
  | .largeInt => if boxes then do setT c (vt .i64); pure true else pure false
  | .null =>
    if let some t := top then setT c (vt (ref true t))
    pure true
  | .valtype ⟨.i32, _⟩ | .valtype ⟨.i64, _⟩ => pure boxes
  | .valtype ⟨.ref ity, _⟩ =>
    let sub (h : HeapType) := G.types.refSub ity ⟨true, h⟩
    let same := match top with | some t => sub t | none => true
    pure <| same || match r.typ with
      | .extern => sub .any
      | .any => sub .extern
      | _ => (sub .extern && top == some .any) || (sub .any && top == some .extern)
  | .unknown | .error | .unknownRef | .collecting _ => pure true
  | _ => pure false

/-- The reference type a cast target stands for, if it is one (an alias expanded). -/
def refTarget (loc : Loc) (t : ValType) : ElabM (Option (RefType × IValType)) := do
  let it ← resolveValType loc t
  match it.typ with
  | .ref r => pure (some (r, it))
  | _ => pure none

/-- `e as t` for a reference target `t` (possibly an alias of one). -/
def castRef (G : GCEnv) (recur : Recur) (i v : Instr Loc) (t : ValType) : ElabM TypedInstr := do
  let loc := i.info
  match ← refTarget loc t with
  | none => fail loc "not a reference cast"
  | some (r, it) =>
    checkHeap G r.typ
    if G.types.topHeap r.typ == some .cont then
      fail loc "not elaborated yet: a continuation ascription is owned by the handlers lane"
    let v' ← recur v
    unless ← castable G (← single v') r do fail loc "this value cannot be cast to the target type"
    return node i (.cast v' (.valtype t)) #[← fresh (.valtype it)]

/-- The constructs whose ownership is decided by their syntax alone. -/
partial def claim? (G : GCEnv) (recur : Recur) (i : Instr Loc) : Option (ElabM TypedInstr) :=
  let loc := i.info
  match construct? G recur none i with
  | some m => some m
  | none => match i.desc with
  | .null => some do return node i .null #[← fresh .null]
  | .nonNull v => some do
    let v' ← recur v
    let c ← single v'
    let r ← match ← getT c with
      | .valtype ⟨.ref r, _⟩ => fresh (vt (.ref ⟨false, r.typ⟩))
      | .unknown | .unknownRef | .null => fresh .unknownRef
      | .error => pure c
      | _ => fail v.info "expected a reference"
    return node i (.nonNull v') #[r]
  | .test v rt => some do
    checkHeap G rt.typ
    let v' ← recur v
    match G.types.topHeap rt.typ with
    | some .cont => fail loc "a continuation type cannot be tested"
    | some t => checkSub G v.info (← single v') ⟨ref true t, none⟩
    | none => pure ()
    return node i (.test v' rt) #[← fresh (vt .i32)]
  | .cast v (.valtype (.ref r)) => some (castRef G recur i v (.ref r))
  | .cast _ (.functype ..) => some do
    fail loc "not elaborated yet: a cast to an inline function type needs a synthesized type (module lane)"
  | .cast v (.ascribed t) => (do
    match v.desc with
    | .hole => none
    | _ => some do
      let it ← resolveValType loc t
      let v' ← checked G recur it v
      return node i (.cast v' (.ascribed t)) #[← fresh (.valtype it)])
  | .structGet v f => some do
    let v' ← recur v
    let n ← receiver G v.info (← single v') .struct "a struct"
    match (G.types.structFields? n).bind (·.find? (·.1.desc == f.desc)) with
    | some (_, ft) => return node i (.structGet v' f) #[← fieldReadType ft f.loc]
    | none => fail f.loc s!"there is no field named `{f.desc}`"
  | .structSet v f x => some do
    let v' ← recur v
    let n ← receiver G v.info (← single v') .struct "a struct"
    match (G.types.structFields? n).bind (·.find? (·.1.desc == f.desc)) with
    | some (_, ft) =>
      unless ft.mutable do fail f.loc s!"the field `{f.desc}` is immutable"
      let x' ← checked G recur (← fieldValType ft f.loc) x
      return node i (.structSet v' f x') #[]
    | none => fail f.loc s!"there is no field named `{f.desc}`"
  | .arrayGet a ix => some do
    let a' ← recur a
    let ix' ← recur ix
    checkSub G ix.info (← single ix') ⟨.i32, none⟩
    let n ← receiver G a.info (← single a') .array "an array"
    let f ← lookupArray G ⟨n, a.info⟩
    return node i (.arrayGet a' ix') #[← fieldReadType f a.info]
  | .arraySet a ix x => some do
    let a' ← recur a
    let ix' ← recur ix
    checkSub G ix.info (← single ix') ⟨.i32, none⟩
    let n ← receiver G a.info (← single a') .array "an array"
    let f ← lookupArray G ⟨n, a.info⟩
    unless f.mutable do fail a.info "the array is immutable"
    let x' ← checked G recur (← fieldValType f a.info) x
    return node i (.arraySet a' ix' x') #[]
  | .castDesc .. | .structDesc .. | .structDefaultDesc .. | .getDescriptor .. => some do
    fail loc "not elaborated yet: custom descriptors (gc lane, not implemented)"
  | .arraySegment .. | .string .. => some do
    fail loc "not elaborated yet: array segments and strings need the module lane's segment tables"
  | _ => none

/-- Elaborate a gc construct; `none`, with the state untouched, for an instruction the
lane does not own: a numeric `as` (also through an alias of a numeric type), or an
ascription of a hole. -/
def elab? (G : GCEnv) (recur : Recur) (i : Instr Loc) : ElabM (Option TypedInstr) := do
  match claim? G recur i with
  | some m => return some (← m)
  | none => match i.desc with
    | .cast v (.valtype (.alias a)) =>
      -- Resolving the alias only reads the module environment.
      match ← refTarget i.info (.alias a) with
      | some _ => return some (← castRef G recur i v (.alias a))
      | none => return none
    | _ => return none

/-- A construction where a value of type `e` is expected; `none` if `i` is not one. -/
def elabChecked? (G : GCEnv) (recur : Recur) (e : IValType) (i : Instr Loc) :
    Option (ElabM TypedInstr) :=
  construct? G recur (some e) i

/-- Hook for the numeric lane's signed casts (`signed_cast`): when the operand is a
packed read (`int8`/`int16`) or a reference, the result cell of `e as t_s`/`t_u`;
`none` when the operand is not a gc value. -/
def signedCastRef? (G : GCEnv) (loc : Loc) (c : Cell) (t : NumType) : ElabM (Option Cell) := do
  let result : ElabM (Option Cell) := do
    some <$> fresh (vt (match t with | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64))
  let toInt := match t with | .i32 | .i64 => true | _ => false
  match ← getT c with
  | .int8 | .int16 =>
    if toInt then result else fail loc "a packed value converts only to i32 or i64"
  | .valtype ⟨.ref r, _⟩ =>
    if toInt && G.types.refSub r ⟨true, .any⟩ then result
    else fail loc "this value cannot be cast to the target type"
  | .null =>
    if toInt then do setT c (vt (ref true .any)); result
    else fail loc "this value cannot be cast to the target type"
  | _ => pure none

/-- Hook for `==`/`!=` (`type_arith`, the reference arms): when either operand is a
reference, check both are `eqref`s and return the `i32` result; `none` for a numeric
comparison. -/
def refEq? (G : GCEnv) (loc : Loc) (c1 c2 : Cell) : ElabM (Option Cell) := do
  let t1 ← getT c1
  let t2 ← getT c2
  let isRef : InferredType → Bool
    | .valtype ⟨.ref _, _⟩ | .null | .unknownRef => true
    | _ => false
  unless isRef t1 || isRef t2 do return none
  let eqref (r : RefType) : ElabM Unit :=
    unless G.types.refSub r ⟨true, .eq⟩ do fail loc "operand types do not match the operator"
  match t1, t2 with
  | .valtype ⟨.ref a, _⟩, .valtype ⟨.ref b, _⟩ => do eqref a; eqref b
  -- Upstream merges the two cells at the right operand's type, in both orders.
  | .valtype ⟨.ref a, _⟩, .null => do eqref a; mergeT c1 c2 t2
  | .null, .valtype ⟨.ref b, _⟩ => do eqref b; mergeT c1 c2 t2
  | .valtype ⟨.ref a, _⟩, .unknownRef | .unknownRef, .valtype ⟨.ref a, _⟩ => eqref a
  | .unknownRef, .unknownRef | .unknownRef, .null | .null, .unknownRef | .null, .null => pure ()
  | .valtype ⟨.ref a, _⟩, .unknown | .valtype ⟨.ref a, _⟩, .error => do mergeT c1 c2 t1; eqref a
  | .unknown, .valtype ⟨.ref b, _⟩ | .error, .valtype ⟨.ref b, _⟩ => do mergeT c1 c2 t2; eqref b
  | .null, .unknown | .null, .error | .unknown, .null | .error, .null =>
    mergeT c1 c2 (vt (ref true .eq))
  | .unknownRef, .unknown | .unknownRef, .error | .unknown, .unknownRef | .error, .unknownRef =>
    mergeT c1 c2 .unknownRef
  | _, _ => fail loc "operand types do not match the operator"
  return some (← fresh (vt .i32))

end Silmaril.Wasm.Wax.Full.Elab.GC
