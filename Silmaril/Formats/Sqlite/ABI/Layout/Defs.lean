module

public import Silmaril.Formats.Sqlite.ABI.Object.Defs
public import Silmaril.Prelude.LayoutTree.Defs

/-! # Named SQLite trees

Storage comes from the ABI at the leaves. The tree keeps SQLite's own
identifiers even if two leaves map to the same storage ID.
-/

@[expose] public section
namespace Silmaril.SqliteABI

open LayoutTree (Tree)

variable {A K : Type}

/-- These x86 tables use pointer storage for both object and function pointers.
Other ABIs can distinguish them via a Profile or an Atom storage function. -/
instance (t : ScalarABI.Target) : ABI.Aligned t Atom where
  size a := ABI.size t a.sysv
  alignment a := ABI.alignment t a.sysv
  positive a := ABI.alignment_pos t a.sysv

/-- A complete declaration can be interpreted under any choice of leaf storage. -/
class Declaration (K : Type) where
  tree : K → (Atom → Layout) → Tree Atom

instance (abi : A) [ABI.Aligned abi Atom] [Declaration K] (x : K) :
    HasLayoutIn abi (Object x) :=
  ⟨(Declaration.tree x (ABI.field abi)).layout⟩

instance (abi : A) [ABI.Aligned abi Atom] [Declaration K] (x : K) :
    HasLayoutTreeIn abi (Object x) Atom :=
  ⟨Declaration.tree x (ABI.field abi), rfl⟩

def Atom.tree (a : Atom) (storage : Atom → Layout) : Tree Atom :=
  .leaf a (storage a)

/-- Aggregate and field names each have their own node. -/
def namedRecord (name : String) (kind : CLayout.Kind) {n : Nat}
    (member : Fin n → String × K) (child : K → Tree Atom) : Tree Atom :=
  .named name (.record kind false n fun i =>
    .named (member i).1 (child (member i).2))

def InternalUnion.tree (u : InternalUnion) (storage : Atom → Layout) : Tree Atom :=
  namedRecord u.cName .union u.fields.get (fun a => a.tree storage)

def Member.tree (m : Member) (storage : Atom → Layout) : Tree Atom :=
  match m with
  | .atom a => a.tree storage
  | .array k n => .array ((Atom.scalar k).tree storage) n
  | .flex a => .array (a.tree storage) 0
  | .embedded u => u.tree storage

def Aggregate.tree (r : Aggregate) (storage : Atom → Layout) : Tree Atom :=
  namedRecord r.cName r.kind r.member (fun m => m.tree storage)

instance : Declaration Atom := ⟨Atom.tree⟩
instance : Declaration Alias := ⟨fun a f => .named a.cName (a.atom.tree f)⟩
instance : Declaration Member := ⟨Member.tree⟩
instance : Declaration Aggregate := ⟨Aggregate.tree⟩
instance : Declaration PublicStruct := ⟨fun s => (Aggregate.header s).tree⟩
instance : Declaration InternalStruct := ⟨fun s => (Aggregate.internal s).tree⟩
instance : Declaration InternalUnion := ⟨InternalUnion.tree⟩
instance : Declaration MethodTable := ⟨fun t => t.aggregate.tree⟩

/-- Placement of the exact children in Aggregate.treeIn_eq. -/
def Aggregate.placement (abi : A) [ABI.Aligned abi Atom] (r : Aggregate) : CLayout.Layout r.count :=
  CLayout.aggregate r.kind false fun i => (treeIn abi (Object (r.member i).2)).layout

/-- Only p4 changes by value in the catalogued stock instruction declarations. -/
def instructionTree (storage : Atom → Layout) (p4 : Tree Atom) : Tree Atom :=
  namedRecord InternalStruct.vdbeOp.cName .struct InternalStruct.vdbeOp.fields.get fun
    | .embedded .p4 => p4
    | m => m.tree storage

namespace V35300

def p4Tree (storage : Atom → Layout) : Tree Atom :=
  namedRecord Variant.p4.cName .union p4Fields.get (fun a => a.tree storage)

def Variant.tree (v : Variant) (storage : Atom → Layout) : Tree Atom :=
  match v with
  | .p4 => p4Tree storage
  | .backup => namedRecord v.cName .struct backupFields.get (fun m => m.tree storage)
  | .vdbeOp => instructionTree storage (p4Tree storage)

instance : Declaration Variant := ⟨Variant.tree⟩

end V35300

namespace V35103

def Variant.tree (v : Variant) (storage : Atom → Layout) : Tree Atom :=
  let p4 := namedRecord Variant.p4.cName .union p4Fields.get (fun a => a.tree storage)
  match v with
  | .p4 => p4
  | .vdbeOp => instructionTree storage p4

instance : Declaration Variant := ⟨Variant.tree⟩

end V35103

/-- Value queries choose the same neutral x86-64 default as type queries. -/
abbrev Declaration.layoutLike (K : Type) [Declaration K] : LayoutLike K :=
  ⟨fun x => layoutOf (Object x)⟩

instance : LayoutLike Atom := Declaration.layoutLike _
instance : LayoutLike Alias := Declaration.layoutLike _
instance : LayoutLike Member := Declaration.layoutLike _
instance : LayoutLike Aggregate := Declaration.layoutLike _
instance : LayoutLike PublicStruct := Declaration.layoutLike _
instance : LayoutLike InternalStruct := Declaration.layoutLike _
instance : LayoutLike InternalUnion := Declaration.layoutLike _
instance : LayoutLike MethodTable := Declaration.layoutLike _
instance : LayoutLike V35103.Variant := Declaration.layoutLike _
instance : LayoutLike V35300.Variant := Declaration.layoutLike _

/-- The header tag stays incomplete even if a private definition shares its name. -/
instance (abi : A) : ABI.PartialLayout abi Handle := ⟨fun _ => .error .opaque⟩
instance (abi : A) (h : Handle) : HasPartialLayoutIn abi (Object h) :=
  ⟨ABI.lookupLayout abi h⟩
instance (abi : A) (h : Handle) : LookupLayoutTreeIn abi (Object h) Atom := ⟨none⟩
instance (h : Handle) : LookupLayoutTree (Object h) Atom := ⟨none⟩

end Silmaril.SqliteABI
