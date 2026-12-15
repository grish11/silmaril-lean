module

public import Silmaril.Prelude.ABI.Placement.Defs
public import Silmaril.Prelude.ScalarABI.Thms

/-! # C object geometry

A profile assigns storage to leaf IDs. By-value nesting is finite. A pointer
is a leaf, so its pointee never enters the layout calculation.
-/

@[expose] public section
namespace Silmaril.CLayout

open OffsetSet
open OffsetSet.Placement (Field Row)
open ScalarABI (CScalar Target)

inductive Kind where
  | struct | union
  deriving DecidableEq, Repr

/-- Packing affects placement in this record only. Inner padding is retained. -/
def effective (packed : Bool) (f : Field) : Field :=
  if packed then .packed f.size else f

/-- Fields are in declaration order with their effective alignments. -/
structure Layout (n : Nat) where
  kind : Kind
  fields : List Field
  length_eq : fields.length = n
  deriving DecidableEq, Repr

def aggregate (kind : Kind) (packed : Bool) {n : Nat} (fields : Fin n → Field) : Layout n :=
  ⟨kind, List.ofFn (fun i => effective packed (fields i)), List.length_ofFn⟩

namespace Layout

variable {n : Nat}

def member (l : Layout n) (i : Fin n) : Field := l.fields[i.val]'(by simp [l.length_eq])

def extent (l : Layout n) : Nat :=
  match l.kind with
  | .struct => Placement.extent l.fields
  | .union => (l.fields.map Field.size).foldr max 0

def alignment (l : Layout n) : Nat := Placement.alignment l.fields

def size (l : Layout n) : Nat := Placement.alignUp l.extent l.alignment

/-- Storage as a member of another object, including tail padding. -/
def field (l : Layout n) : Field :=
  ⟨l.size, l.alignment, Placement.alignment_pos l.fields⟩

def rows (l : Layout n) : List Row :=
  match l.kind with
  | .struct => Placement.place l.fields
  | .union => l.fields.mapIdx fun i f => ⟨i, ⟨0, f.size⟩, f.align, f.positive⟩

@[simp] theorem rows_length (l : Layout n) : l.rows.length = n := by
  cases h : l.kind <;> simp [rows, h, l.length_eq]

def row (l : Layout n) (i : Fin n) : Row := l.rows[i.val]'(by simp)

def offset (l : Layout n) (i : Fin n) : Nat := (l.row i).span.start

end Layout

/-- A fixed vocabulary of leaf types, extended by finite arrays and records. -/
inductive Ty (ι : Type) where
  | leaf (id : ι)
  | array (elem : Ty ι) (length : Nat)
  | record (kind : Kind) (packed : Bool) (n : Nat) (members : Fin n → Ty ι)

variable {ι A : Type} {n : Nat}

def Ty.field (t : Ty ι) (abi : A) [ABI.Aligned abi ι] : Field :=
  match t with
  | .leaf id => ABI.field abi id
  | .array elem count =>
    let f := elem.field abi
    { f with size := f.size * count }
  | .record kind packed _ members =>
    (aggregate kind packed fun i => (members i).field abi).field

def Ty.map {κ : Type} (f : ι → κ) : Ty ι → Ty κ
  | .leaf id => .leaf (f id)
  | .array elem count => .array (elem.map f) count
  | .record kind packed n members => .record kind packed n fun i => (members i).map f

instance (abi : A) [ABI.Aligned abi ι] : ABI.Aligned abi (Ty ι) where
  size t := (t.field abi).size
  alignment t := (t.field abi).align
  positive t := (t.field abi).positive

structure Record (ι : Type) (n : Nat) where
  kind : Kind := .struct
  packed : Bool := false
  members : Fin n → Ty ι

def Record.ty (r : Record ι n) : Ty ι := .record r.kind r.packed n r.members

def Record.layout (r : Record ι n) (abi : A) [ABI.Aligned abi ι] : Layout n :=
  aggregate r.kind r.packed fun i => (r.members i).field abi

def Record.map {κ : Type} (f : ι → κ) (r : Record ι n) : Record κ n :=
  ⟨r.kind, r.packed, fun i => (r.members i).map f⟩

def Record.defaultLayout (r : Record CScalar n) : Layout n := r.layout Target.x86_64SysV

/-- A finite family with stable IDs and a separate field count for each ID. -/
structure Family (ι : Type) (k : Nat) where
  count : Fin k → Nat
  record : (id : Fin k) → Record ι (count id)

def Family.layouts {k : Nat} (f : Family ι k) (abi : A) [ABI.Aligned abi ι]
    (id : Fin k) : Layout (f.count id) := (f.record id).layout abi

/-- Use these records as the leaf IDs of a subsequent family. -/
def Family.profile {k : Nat} (f : Family ι k) (abi : A) [ABI.Aligned abi ι] :
    ABI.LayoutFn (Fin k) :=
  ⟨fun id => (f.layouts abi id).field.toPair, fun id => (f.layouts abi id).field.positive⟩

/-- Geometry only. A byte codec must separately agree with the selected profile. -/
class HasType (α : Type) where
  ty : Ty CScalar

def storage (α : Type) [HasType α] (abi : Target := .x86_64SysV) : Field :=
  (HasType.ty α).field abi

instance : HasType UInt8 := ⟨.leaf .unsignedChar⟩
instance : HasType Int8 := ⟨.leaf .signedChar⟩
instance : HasType UInt16 := ⟨.leaf .unsignedShort⟩
instance : HasType Int16 := ⟨.leaf .short⟩
instance : HasType UInt32 := ⟨.leaf .unsignedInt⟩
instance : HasType Int32 := ⟨.leaf .int⟩
instance : HasType UInt64 := ⟨.leaf .unsignedLongLong⟩
instance : HasType Int64 := ⟨.leaf .longLong⟩
instance : HasType Float := ⟨.leaf .double⟩
instance : HasType Float32 := ⟨.leaf .float⟩

/-- Explicit C rank, independent of the Lean carrier and its byte width. -/
structure Ranked (rank : CScalar) (α : Type) where
  value : α

instance (rank : CScalar) (α : Type) : HasType (Ranked rank α) := ⟨.leaf rank⟩

end Silmaril.CLayout
