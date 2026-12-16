module

public import Silmaril.Machine.SQLiteCSL.Mixed.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Thms

/-! # SQLite string and scratch-buffer clients -/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Clients

open MemInterface.V2.Sail
open Buffer Mixed

/-- Metadata for the nonempty in-capacity branch of sqlite3_str_append. -/
structure Append where
  text : Alloc.Ref
  source : Alloc.Ref
  used : Nat
  count : Nat
  allocated : Nat

def Append.dst (a : Append) := a.text.advance a.used
def Append.len (a : Append) := a.used + a.count
def Append.refs (a : Append) : ResourceMix.Tickets := ⟨some a.dst, some a.source⟩
def Append.cmd (a : Append) : Bulk.Call := ⟨a.dst.address, .memcpy a.source.address, a.count⟩

def Append.fast (a : Append) (b : Box) : Prop :=
  b.ptr = some a.text ∧ 0 < a.count ∧ a.len < a.allocated ∧ a.allocated < 2^31 ∧
    (∃ x, b.heap.check a.text .write a.allocated = .ok x) ∧
    ∃ y, b.heap.check a.source .read a.count = .ok y

def Append.output (a : Append) (b u : Box) : Prop :=
  ∀ j, u.heap.bytes (a.text.address+j) =
    if a.used ≤ j ∧ j < a.len then b.heap.bytes (a.source.address+(j-a.used))
    else b.heap.bytes (a.text.address+j)

/-- Scratch-buffer clients deliberately initialize the entire requested
span on successful resize. They skip the fill on either NULL reply. -/
def fill (r : Alloc.Ref) (n : BitVec 64) : Bulk.Call := ⟨r.address, .memset 0, n.toNat⟩

def clear (key t : Nat) (n : BitVec 64) : Action Unit := fun s b _ =>
  match b.reply with
  | none => some b
  | some r => copy key t ⟨some r, none⟩ (fill r n) s b ()

def scratch (l : SQLiteCSL.Mutex.Lock Box) (t i : Nat) (n : BitVec 64) :=
  (applyAt l.key t i (resize n)).seq (applyAt l.key t i (clear l.key t n))

def Initialized (n : BitVec 64) (b : Box) : Prop :=
  b.ready ∧ ∀ r, b.reply = some r → b.ptr = some r ∧
    ∀ j < n.toNat, b.heap.bytes (r.address+j) = some 0

end Silmaril.Machine.SQLiteCSL.Clients
