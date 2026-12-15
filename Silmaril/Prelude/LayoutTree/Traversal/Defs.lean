module

public import Silmaril.Prelude.LayoutTree.Defs
public import Silmaril.Prelude.LayoutTree.Normal.Defs

/-! # Paths in C storage

Offsets are relative to the original root. A path retains declaration indices
even when several alternatives have the same name, storage and offset.
-/

@[expose] public section
namespace Silmaril.LayoutTree

variable {ι A : Type} {n : Nat}

def Tree.ofList (k : CLayout.Kind) (packed : Bool) (ms : List (Tree ι)) : Tree ι :=
  .record k packed ms.length ms.get

/-- Reject a declaration with any unresolved leaf, even an array of length zero.
The leaf-level reason is available from `ABI.lookupLayout`. -/
def resolve? (abi : A) [ABI.PartialLayout abi ι] : CLayout.Ty ι → Option (Tree ι)
  | .leaf id => (ABI.lookupLayout abi id).toOption.map (.leaf id)
  | .array t n => (resolve? abi t).map fun e => .array e n
  | .record k p n ms =>
    (Indexed.collect? fun i => resolve? abi (ms i)).map (.record k p n)

/-- Resolve an indexed family without enumerating its IDs. -/
def resolveFamily {I : Type} (abi : A) [ABI.Aligned abi ι] (types : I → CLayout.Ty ι) :
    I → Tree ι := fun i => resolve abi (types i)

def ofRecords (abi : A) [ABI.Aligned abi ι] (f : CLayout.Family ι n) : Fin n → Tree ι :=
  resolveFamily abi fun i => (f.record i).ty

inductive Step where
  | name (label : String)
  | member (kind : CLayout.Kind) (packed : Bool) (index : Nat)
  | element (index : Nat)
  deriving Repr, DecidableEq

/-- Structural indices are sufficient to address a node. Names are metadata. -/
def Step.index? : Step → Option Nat
  | .name _ => none
  | .member _ _ i | .element i => some i

structure Position where
  offset : Nat := 0
  path : List Step := []
  deriving Repr, DecidableEq

def Position.down (p : Position) (step : Step) (delta : Nat) : Position :=
  ⟨p.offset + delta, p.path ++ [step]⟩

def Position.indices (p : Position) : List Nat := p.path.filterMap Step.index?

/-- The leaf keeps its intrinsic alignment, which need not divide its offset. -/
structure Placed (ι : Type) extends Position where
  id : ι
  storage : Layout
  deriving Repr, DecidableEq

/-- Ordered nonoverlapping leaves with distinct addresses, even at size zero. -/
def Placed.Before (x y : Placed ι) : Prop :=
  x.offset + x.storage.size ≤ y.offset ∧ x.toPosition.indices ≠ y.toPosition.indices

/-- Translate geometry to ordered conjunctions and choices. The child functions
keep arrays and union alternatives lazy. Layout is computed before selecting. -/
def Tree.walk : Tree ι → Position → General (Placed ι)
  | .leaf id f, pos => .leaf ⟨pos, id, f⟩
  | .named s t, pos => t.walk (pos.down (.name s) 0)
  | .array t count, pos =>
    let stride := t.layout.size
    .all count fun i => t.walk (pos.down (.element i) (stride * i))
  | .record k p n ms, pos =>
    let l := CLayout.aggregate k p fun i => (ms i).layout
    let cs := fun i => (ms i).walk (pos.down (.member k p i) (l.offset i))
    match k with
    | .struct => .all n cs
    | .union => .any n cs

def Tree.general (t : Tree ι) := t.walk {}

/-- Follow just one path. Out-of-range indices and paths stopping before a
leaf or continuing past one return none. -/
def General.leafAt? {α : Type} : General α → List Nat → Option α
  | .leaf x, [] => some x
  | .all n cs, i :: rest | .any n cs, i :: rest =>
    if h : i < n then (cs ⟨i, h⟩).leafAt? rest else none
  | _, _ => none

def Tree.leafAt? (t : Tree ι) (indices : List Nat) : Option (Placed ι) :=
  t.general.leafAt? indices

/-- A flat struct keeps the enclosing size and alignment. Re-placing the
leaves would lose inner padding and the space reserved for larger arms. -/
structure FlatStruct (ι : Type) where
  layout : Layout
  fields : List (Placed ι)

instance : LayoutLike (FlatStruct ι) := ⟨FlatStruct.layout⟩

/-- An indexed union of positioned structs sharing the same storage. -/
structure TopUnion (ι : Type) where
  layout : Layout
  alternatives : DNF (Placed ι)

instance : LayoutLike (TopUnion ι) := ⟨TopUnion.layout⟩

def TopUnion.select (u : TopUnion ι) (i : u.alternatives.Index) : FlatStruct ι :=
  ⟨u.layout, u.alternatives.flatten i⟩

def FlatStruct.singleton (s : FlatStruct ι) : TopUnion ι :=
  ⟨s.layout, .singleton (.ofList (s.fields.map Conj.leaf))⟩

def Tree.flatten (t : Tree ι) : TopUnion ι := ⟨t.layout, t.general.dnf⟩

/-- Materialize one variant by a path-dependent choice of arm. -/
def Tree.select? (t : Tree ι) (pick : List Nat → Nat) : Option (FlatStruct ι) :=
  (t.general.choose? pick).map t.flatten.select

end Silmaril.LayoutTree
