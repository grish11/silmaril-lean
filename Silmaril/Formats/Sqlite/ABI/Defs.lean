module

public import Silmaril.Formats.Sqlite.ABI.Declarations.Defs
public import Silmaril.Prelude.CLayout.Defs

/-! # SQLite C object layouts

A profile maps SQLite leaf types to IDs understood by the caller's C ABI.
By-value unions and array members keep their structure under this map.
-/

@[expose] public section
namespace Silmaril.SqliteABI

open CLayout (Ty Record Layout)
open ScalarABI (CScalar)

structure Profile (A ι : Type) where
  abi : A
  idOf : Atom → ι

/-- Linux x86-64, LP64. Object and function pointers use the same storage. -/
def sysv : Profile ScalarABI.Target CScalar := ⟨.x86_64SysV, Atom.sysv⟩

variable {A ι : Type}

instance (p : Profile A ι) [ABI.Aligned p.abi ι] : ABI.Aligned p Atom where
  size a := ABI.size p.abi (p.idOf a)
  alignment a := ABI.alignment p.abi (p.idOf a)
  positive a := ABI.alignment_pos p.abi (p.idOf a)

instance (p : Profile A ι) [ABI.Aligned p.abi ι] : ABI.Aligned p Alias where
  size a := ABI.size p a.atom
  alignment a := ABI.alignment p a.atom
  positive a := ABI.alignment_pos p a.atom

def InternalUnion.record (u : InternalUnion) (idOf : Atom → ι) : Record ι u.fields.length where
  kind := .union
  packed := false
  members i := .leaf (idOf (u.fields.get i).2)

/-- A zero count models the base layout of a flexible tail only. -/
def Member.ty (m : Member) (idOf : Atom → ι) : Ty ι :=
  match m with
  | .atom a => .leaf (idOf a)
  | .array k count => .array (.leaf (idOf (.scalar k))) count
  | .flex a => .array (.leaf (idOf a)) 0
  | .embedded u => (u.record idOf).ty

/-- Only complete declarations have an aggregate code. -/
inductive Aggregate where
  | header (s : PublicStruct)
  | internal (s : InternalStruct)
  | union (u : InternalUnion)
  deriving Repr, DecidableEq

namespace Aggregate

def cName : Aggregate → String
  | .header s => s.cName
  | .internal s => s.cName
  | .union u => u.cName

def count : Aggregate → Nat
  | .header s => s.fields.length
  | .internal s => s.fields.length
  | .union u => u.fields.length

def member : (r : Aggregate) → Fin r.count → String × Member
  | .header s, i => s.fields.get i
  | .internal s, i => s.fields.get i
  | .union u, i => let f := u.fields.get i; (f.1, .atom f.2)

def kind : Aggregate → CLayout.Kind
  | .union _ => .union
  | .header _ | .internal _ => .struct

def record (r : Aggregate) (idOf : Atom → ι) : Record ι r.count where
  kind := r.kind
  packed := false
  members i := (r.member i).2.ty idOf

def layout (r : Aggregate) (p : Profile A ι) [ABI.Aligned p.abi ι] : Layout r.count :=
  (r.record p.idOf).layout p.abi

instance (p : Profile A ι) [ABI.Aligned p.abi ι] : ABI.Aligned p Aggregate where
  size r := (r.layout p).field.size
  alignment r := (r.layout p).field.align
  positive r := (r.layout p).field.positive

/-- Declaration lookup. Unrecognised names have no index, even in a union. -/
def index? (r : Aggregate) (name : String) : Option (Fin r.count) :=
  (List.finRange r.count).find? fun i => (r.member i).1 == name

def offset? (r : Aggregate) (p : Profile A ι) [ABI.Aligned p.abi ι]
    (name : String) : Option Nat :=
  (r.index? name).map (r.layout p).offset

end Aggregate

/-- Three versioned callback tables used by the default library. -/
inductive MethodTable where
  | ioMethods | vfs | vtabModule
  deriving Repr, DecidableEq

namespace MethodTable

def aggregate : MethodTable → Aggregate
  | .ioMethods => .header .ioMethods
  | .vfs => .header .vfs
  | .vtabModule => .header .vtabModule

/-- Zero-based boundaries marked in sqlite3.h. Only callback fields qualify. -/
def since? (t : MethodTable) (i : Fin t.aggregate.count) : Option Nat :=
  match (t.aggregate.member i).2 with
  | .atom (.callback _) =>
    some <| match t with
      | .ioMethods => if i.val < 13 then 1 else if i.val < 17 then 2 else 3
      | .vfs => if i.val < 18 then 1 else if i.val < 19 then 2 else 3
      | .vtabModule => if i.val < 20 then 1 else if i.val < 23 then 2 else
          if i.val < 24 then 3 else 4
  | _ => none

/-- A known callback slot permitted by iVersion. The pointer may still be null. -/
def offset? (t : MethodTable) (p : Profile A ι) [ABI.Aligned p.abi ι]
    (version : Nat) (name : String) : Option Nat := do
  let i ← t.aggregate.index? name
  let first ← t.since? i
  if first ≤ version then some ((t.aggregate.layout p).offset i) else none

end MethodTable
end Silmaril.SqliteABI
