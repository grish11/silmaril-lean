module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # The gc lane: declared types and reference subtyping

The type table the gc lane reads, and the subtyping relation on reference types.
Upstream (`src/lib-wasm/types.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/types.ml),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) interns every recursion group, so
two structurally equal groups get the same type ids; `heap_subtype` and `val_subtype`
then compare ids. Here types stay named, and the relation is computed on names. It is
meant to be the same relation; that is checked on discriminating fixtures (mutually
recursive groups, member order, group size, finality), not proved:

* `TypeTable.equiv` is iso-recursive type equality. Two names are equivalent when they
  sit at the same position of recursion groups of the same length whose members are
  equal member by member. A reference inside a group to a member of the same group is
  compared by its position; any other reference is compared by `equiv` again. Field
  names are not part of a type.
* `TypeTable.declSub` follows declared supertypes (`subtype i i'` on ids), comparing
  each step with `equiv`.
* `heapSub`, `refSub`, `valSub` transcribe `heap_subtype`, `ref_subtype`, `val_subtype`.
  The `exact` heap types of custom descriptors are included: `exact x` is below
  `type_ x`, and is above only bottom types.
* `topHeap` is `top_heap_type` of `typing.ml`.

Names unknown to the table belong to no hierarchy, so every relation involving them is
false. The typer reports an unbound name before it asks (`lookup`).

The table is filled by the module lane, which owns type declarations: it is given
already resolved, with value-type aliases expanded and `..` struct splices
expanded. A value-type alias left in a definition is compared by its name.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.GC

/-- A declared type: its name, recursion group and position in it, and definition. -/
structure TypeDef where
  name : String
  group : Nat
  pos : Nat
  sub : SubType
  deriving Repr, Inhabited

/-- The declared types of a module, in declaration order. -/
abbrev TypeTable := List TypeDef

/-- The four kinds of composite type. -/
inductive Kind where
  | func | struct | array | cont
  deriving DecidableEq, Repr, Inhabited

namespace TypeTable

/-- One table entry per member of each recursion group, groups numbered in order. -/
def ofRecTypes (gs : List RecType) : TypeTable :=
  (gs.zipIdx.map fun (g, gi) => g.zipIdx.map fun (m, p) => ⟨m.desc.1.desc, gi, p, m.desc.2⟩).flatten

/-- The type names a definition refers to. -/
def subRefs (s : SubType) : List String :=
  let heap : HeapType → List String
    | .type_ x | .exact x => [x.desc]
    | _ => []
  let val : ValType → List String
    | .ref r => heap r.typ
    | _ => []
  let stor : StorageType → List String
    | .value v => val v
    | .packed _ => []
  let comp := match s.typ with
    | .func f => f.params.flatMap (val ·.desc.2) ++ f.results.flatMap val
    | .struct fs => fs.flatMap (stor ·.desc.2.typ)
    | .array f => stor f.typ
    | .cont x => [x.desc]
  comp ++ ([s.supertype, s.descriptor, s.describes].filterMap id).map (·.desc)

/-- A table from a flat list of definitions, without their recursion groups (the shape
of `ModuleEnv.types`). Groups are reconstructed as the smallest contiguous runs closed
under forward references: a definition that refers to a later one shares its group.
This is exact unless the source put a member in a `rec` group that no other member
refers to forward (then the group is split here, and equality with another module's
type may differ); `ofRecTypes` is exact. -/
def ofFlat (ds : List (String × SubType)) : TypeTable := Id.run do
  let arr := ds.toArray
  let idx (n : String) : Option Nat := arr.findIdx? (·.1 == n)
  let mut out : Array TypeDef := #[]
  let mut i := 0
  let mut g := 0
  while i < arr.size do
    let mut stop := i
    let mut k := i
    while k ≤ stop && k < arr.size do
      for r in subRefs arr[k]!.2 do
        if let some j := idx r then
          if j > stop then stop := j
      k := k + 1
    for p in [0:stop + 1 - i] do
      let (n, sub) := arr[i + p]!
      out := out.push ⟨n, g, p, sub⟩
    i := stop + 1
    g := g + 1
  return out.toList

def lookup (T : TypeTable) (n : String) : Option TypeDef := T.find? (·.name == n)

def kind? (T : TypeTable) (n : String) : Option Kind :=
  (T.lookup n).map fun d => match d.sub.typ with
    | .func _ => .func | .struct _ => .struct | .array _ => .array | .cont _ => .cont

def isKind (T : TypeTable) (k : Kind) (n : String) : Bool := T.kind? n == some k

def groupSize (T : TypeTable) (g : Nat) : Nat := (T.filter (·.group == g)).length

namespace Shape

/-! Structural equality of definitions, given how to compare two type references. -/

variable (r : Ident → Ident → Bool)

def heapEq : HeapType → HeapType → Bool
  | .type_ x, .type_ y | .exact x, .exact y => r x y
  | .type_ _, _ | .exact _, _ | _, .type_ _ | _, .exact _ => false
  | a, b => a == b

def valEq : ValType → ValType → Bool
  | .ref a, .ref b => a.nullable == b.nullable && heapEq r a.typ b.typ
  | .alias a, .alias b => a.desc == b.desc
  | .ref _, _ | _, .ref _ | .alias _, _ | _, .alias _ => false
  | a, b => a == b

def storageEq : StorageType → StorageType → Bool
  | .value a, .value b => valEq r a b
  | .packed a, .packed b => a == b
  | _, _ => false

def fieldEq (a b : FieldType) : Bool := a.mutable == b.mutable && storageEq r a.typ b.typ

def listEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEq eq as bs
  | _, _ => false

def optEq : Option Ident → Option Ident → Bool
  | none, none => true
  | some x, some y => r x y
  | _, _ => false

def compEq : CompType → CompType → Bool
  | .func a, .func b =>
    listEq (valEq r) (a.params.map (·.desc.2)) (b.params.map (·.desc.2)) &&
      listEq (valEq r) a.results b.results
  | .struct a, .struct b => listEq (fun f g => fieldEq r f.desc.2 g.desc.2) a b
  | .array a, .array b => fieldEq r a b
  | .cont x, .cont y => r x y
  | _, _ => false

def subEq (a b : SubType) : Bool :=
  a.final == b.final && optEq r a.supertype b.supertype && optEq r a.descriptor b.descriptor &&
    optEq r a.describes b.describes && compEq r a.typ b.typ

end Shape

/-- `equiv` with explicit fuel: well-formed groups only refer to earlier groups, so
fuel equal to the table length suffices. Out of fuel, distinct names are
inequivalent. -/
def equivN (T : TypeTable) : Nat → String → String → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || match T.lookup a, T.lookup b with
    | some da, some db =>
      -- References from group `da.group` (left) and `db.group` (right).
      let ref (x y : Ident) : Bool := match T.lookup x.desc, T.lookup y.desc with
        | some dx, some dy =>
          if dx.group == da.group || dy.group == db.group then
            dx.group == da.group && dy.group == db.group && dx.pos == dy.pos
          else equivN T n x.desc y.desc
        | _, _ => x.desc == y.desc
      da.pos == db.pos && T.groupSize da.group == T.groupSize db.group &&
        (T.filter (·.group == da.group)).all fun ma =>
          (T.filter (·.group == db.group)).any fun mb =>
            ma.pos == mb.pos && Shape.subEq ref ma.sub mb.sub
    | _, _ => false

/-- Iso-recursive type equality of two declared names. -/
def equiv (T : TypeTable) (a b : String) : Bool := T.equivN (T.length + 1) a b

/-- `subtype i i'` on declared types: `a`'s chain of declared supertypes reaches a
type equivalent to `b`. -/
def declSub (T : TypeTable) (a b : String) : Bool := go (T.length + 1) a
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, x => T.equiv x b || match T.lookup x with
      | some d => match d.sub.supertype with
        | some p => go n p.desc
        | none => false
      | none => false

/-- `heap_subtype` (first argument below the second). -/
def heapSub (T : TypeTable) (h h' : HeapType) : Bool :=
  let agg (i : Ident) := T.isKind .struct i.desc || T.isKind .array i.desc
  match h' with
  | .func => match h with
    | .func | .noFunc => true
    | .type_ i | .exact i => T.isKind .func i.desc
    | _ => false
  | .noFunc => match h with | .noFunc => true | _ => false
  | .exn => match h with | .exn | .noExn => true | _ => false
  | .noExn => match h with | .noExn => true | _ => false
  | .cont => match h with
    | .cont | .noCont => true
    | .type_ i | .exact i => T.isKind .cont i.desc
    | _ => false
  | .noCont => match h with | .noCont => true | _ => false
  | .extern => match h with | .extern | .noExtern => true | _ => false
  | .noExtern => match h with | .noExtern => true | _ => false
  | .any => match h with
    | .any | .eq | .i31 | .struct | .array | .none => true
    | .type_ i | .exact i => agg i
    | _ => false
  | .eq => match h with
    | .eq | .i31 | .struct | .array | .none => true
    | .type_ i | .exact i => agg i
    | _ => false
  | .i31 => match h with | .i31 | .none => true | _ => false
  | .struct => match h with
    | .struct | .none => true
    | .type_ i | .exact i => T.isKind .struct i.desc
    | _ => false
  | .array => match h with
    | .array | .none => true
    | .type_ i | .exact i => T.isKind .array i.desc
    | _ => false
  | .none => match h with | .none => true | _ => false
  | .type_ i' => match h with
    | .type_ i | .exact i => T.declSub i.desc i'.desc
    | .none => agg i'
    | .noFunc => T.isKind .func i'.desc
    | .noCont => T.isKind .cont i'.desc
    | _ => false
  | .exact i' => match h with
    | .exact i => T.equiv i.desc i'.desc
    | .none => agg i'
    | .noFunc => T.isKind .func i'.desc
    | .noCont => T.isKind .cont i'.desc
    | _ => false

/-- `ref_subtype`. -/
def refSub (T : TypeTable) (r r' : RefType) : Bool :=
  (!r.nullable || r'.nullable) && T.heapSub r.typ r'.typ

/-- `val_subtype`: reference subtyping, equality on the other value types. -/
def valSub (T : TypeTable) : ValType → ValType → Bool
  | .ref r, .ref r' => T.refSub r r'
  | .ref _, _ | _, .ref _ => false
  | .alias a, .alias b => a.desc == b.desc
  | .alias _, _ | _, .alias _ => false
  | a, b => a == b

/-- `top_heap_type`: the top of a heap type's hierarchy; `none` for an unknown name. -/
def topHeap (T : TypeTable) : HeapType → Option HeapType
  | .any | .eq | .i31 | .struct | .array | .none => some .any
  | .func | .noFunc => some .func
  | .exn | .noExn => some .exn
  | .cont | .noCont => some .cont
  | .extern | .noExtern => some .extern
  | .type_ i | .exact i => (T.kind? i.desc).map fun
    | .struct | .array => .any
    | .func => .func
    | .cont => .cont

/-- A struct type's fields, in declaration order. -/
def structFields? (T : TypeTable) (n : String) : Option (List (Ident × FieldType)) :=
  match (T.lookup n).map (·.sub.typ) with
  | some (CompType.struct fs) => some (fs.map (·.desc))
  | _ => none

/-- An array type's element field. -/
def arrayField? (T : TypeTable) (n : String) : Option FieldType :=
  match (T.lookup n).map (·.sub.typ) with
  | some (CompType.array f) => some f
  | _ => none

/-- `infer_struct_by_fields`: the unique struct type whose field names, as a set, are
`names`; `none` when no type or several match. -/
def structByFields (T : TypeTable) (names : List String) : Option String :=
  let sameSet (fs : List String) := fs.all names.contains && names.all fs.contains
  match T.filter (fun d => match d.sub.typ with
      | .struct fs => sameSet (fs.map (·.desc.1.desc))
      | _ => false) with
  | [d] => some d.name
  | _ => none

end TypeTable

/-- `field_has_default`: a packed, numeric or nullable reference field. -/
def fieldHasDefault (f : FieldType) : Bool :=
  match f.typ with
  | .packed _ => true
  | .value (.ref r) => r.nullable
  | .value _ => true

/-! ## Least upper bounds (`heap_lub`, `val_lub`) and `diff_ref_type`

Pure, so that the shared join (`Elab.Lane.joinCells`) can use them as well as the gc
lane. -/

/-- `immediate_supertype`. -/
def immediateSuper (d : TypeDef) : HeapType :=
  match d.sub.supertype, d.sub.typ with
  | some t, _ => .type_ t
  | none, .struct _ => .struct
  | none, .array _ => .array
  | none, .func _ => .func
  | none, .cont _ => .cont

/-- The interned id of a declared name: the first entry equivalent to it. -/
def canonIdx (T : TypeTable) (n : String) : Option Nat :=
  T.findIdx? fun d => T.equiv d.name n

def isBottom : HeapType → Bool
  | .none | .noFunc | .noExtern | .noExn | .noCont => true
  | _ => false

/-- `heap_lub` on the abstract heap types. -/
def abstractLub : HeapType → HeapType → Option HeapType
  | .none, .none => some .none
  | .none, .i31 | .i31, .i31 | .i31, .none => some .i31
  | .none, .struct | .struct, .struct | .struct, .none => some .struct
  | .none, .array | .array, .array | .array, .none => some .array
  | .none, .eq | .i31, .eq | .struct, .eq | .array, .eq | .eq, .eq
  | .eq, .none | .eq, .i31 | .eq, .struct | .eq, .array
  | .struct, .i31 | .array, .i31 | .i31, .struct | .i31, .array
  | .struct, .array | .array, .struct => some .eq
  | .none, .any | .i31, .any | .struct, .any | .array, .any | .eq, .any | .any, .any
  | .any, .none | .any, .eq | .any, .i31 | .any, .struct | .any, .array => some .any
  | .noFunc, .noFunc => some .noFunc
  | .noFunc, .func | .func, .func | .func, .noFunc => some .func
  | .noExtern, .noExtern => some .noExtern
  | .noExtern, .extern | .extern, .extern | .extern, .noExtern => some .extern
  | .noExn, .noExn => some .noExn
  | .noExn, .exn | .exn, .exn | .exn, .noExn => some .exn
  | .noCont, .noCont => some .noCont
  | .noCont, .cont | .cont, .cont | .cont, .noCont => some .cont
  | _, _ => none

/-- `heap_lub`: walk the later-declared side up its supertypes until both meet. -/
def heapLub (T : TypeTable) (h₁ h₂ : HeapType) : Option HeapType :=
  go (2 * T.length + 4) h₁ h₂
where
  go : Nat → HeapType → HeapType → Option HeapType
    | 0, _, _ => none
    | n + 1, h₁, h₂ =>
      if isBottom h₁ && T.topHeap h₁ == T.topHeap h₂ then some h₂
      else if isBottom h₂ && T.topHeap h₁ == T.topHeap h₂ then some h₁
      else match h₁, h₂ with
      | .exact a, .exact b => if T.equiv a.desc b.desc then some h₁ else go n (.type_ a) (.type_ b)
      | .exact a, h => go n (.type_ a) h
      | h, .exact b => go n h (.type_ b)
      | .type_ a, .type_ b =>
        match T.lookup a.desc, T.lookup b.desc, canonIdx T a.desc, canonIdx T b.desc with
        | some da, some db, some i, some j =>
          if i > j then go n (immediateSuper da) h₂
          else if j > i then go n h₁ (immediateSuper db)
          else some h₁
        | _, _, _, _ => none
      | .type_ a, h => match T.lookup a.desc with
        | some da => go n (immediateSuper da) h
        | none => none
      | h, .type_ b => match T.lookup b.desc with
        | some db => go n h (immediateSuper db)
        | none => none
      | a, b => abstractLub a b

/-- `val_lub` on references. -/
def refLub (T : TypeTable) (a b : RefType) : Option RefType :=
  (heapLub T a.typ b.typ).map fun h => ⟨a.nullable || b.nullable, h⟩

/-- `diff_ref_type`: what remains of `a` once the values of `b` are removed. -/
def diffRef (a b : RefType) : RefType := ⟨a.nullable && !b.nullable, a.typ⟩

end Silmaril.Wasm.Wax.Full.Elab.GC
