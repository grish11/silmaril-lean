module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Facts

/-! Stateless executable providers and their single projection into semantic facts. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

/-- `none` covers missing or incomplete archive reads. `some []` certifies an empty
archive. Present nodes need not exhaust a directory. A false flag asserts nothing. -/
class Observer (α : Type) where
  completeArchive? : α → Option (List Row)
  present : α → List (String × Node)
  vacant : α → String → Bool
  reserved : α → String → Bool

instance : Observer Observations where
  completeArchive? o := some o.archive
  present o := o.present
  vacant o r := o.vacant.contains r
  reserved o r := o.reserved.contains r

variable {α : Type} [Observer α]

def facts (o : α) : Facts
  | .complete xs => Observer.completeArchive? o = some xs
  | .present p n => (p, n) ∈ Observer.present o
  | .vacant r => Observer.vacant o r = true
  | .reserved r => Observer.reserved o r = true

/-- Exact agreement includes which facts are missing. -/
def Lawful (o : α) (w : World) : Prop := (facts o).Equiv w.has

def occupiedRoot (o : α) (e : Entry) : Bool :=
  let r := top e.row.name
  Observer.reserved o r || (Observer.present o).any (fun p => top p.1 == r)

def Observations.world (o : Observations) (h : (facts o).Consistent) : World :=
  ⟨facts o, h⟩

end Silmaril.Formats.Sqlite.Sqlar.Logical
