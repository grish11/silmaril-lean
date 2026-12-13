module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Observer

/-! A complete ordinal listing plus point reads, and a projection that hides
destination facts. Neither adapter makes a partial archive appear complete. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

/-- `some n` certifies that slots `[0,n)` exhaust the logical row sequence.
A point read may still be unavailable. Slots are ordinals, never SQLite rowids. -/
structure Indexed where
  completeCount? : Option Nat
  member? : Nat → Option Row
  present : List (String × Node) := []
  vacant : List String := []
  reserved : List String := []

namespace Indexed

def collect (get : Nat → Option Row) (start : Nat) : Nat → Option (List Row)
  | 0 => some []
  | n + 1 => do
    let row ← get start
    let rest ← collect get (start + 1) n
    return row :: rest

instance : Observer Indexed where
  completeArchive? i := i.completeCount?.bind (collect i.member? 0)
  present i := i.present
  vacant i r := i.vacant.contains r
  reserved i r := i.reserved.contains r

def ofSnapshot (o : Observations) : Indexed :=
  let rows := o.archive.toArray
  ⟨some rows.size, fun j => rows[j]?, o.present, o.vacant, o.reserved⟩

/-- Agreement can be established one slot at a time. Out-of-range reads are unused. -/
structure Adequate (i : Indexed) (o : Observations) : Prop where
  count : i.completeCount? = some o.archive.length
  members : ∀ j, j < o.archive.length → i.member? j = o.archive[j]?
  present : i.present = o.present
  vacant : i.vacant = o.vacant
  reserved : i.reserved = o.reserved

end Indexed

/-- Restrict any observer to its archive evidence. Suppressed flags assert nothing. -/
structure ArchiveOnly (α : Type) where
  source : α

instance {α : Type} [Observer α] : Observer (ArchiveOnly α) where
  completeArchive? o := Observer.completeArchive? o.source
  present _ := []
  vacant _ _ := false
  reserved _ _ := false

end Silmaril.Formats.Sqlite.Sqlar.Logical
