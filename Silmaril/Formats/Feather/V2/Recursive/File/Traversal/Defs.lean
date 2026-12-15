module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Reader.Defs
public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs

/-! Independent per-block evidence and cumulative accounting. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.File.Traversal

open Position
open Arrow (FileBlock)
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Batch (Limits)

def cuts (xs : List Selected) : List Nat := xs.map (·.observation.rowCount)

def Counts.add (u : Counts) (xs : List Selected) : Counts :=
  ⟨u.records + xs.length, u.rows + (cuts xs).sum, u.slots + (xs.map Selected.slots).sum⟩

def total (xs : List Selected) : Counts := Counts.add {} xs

def Fits (cap u : Counts) : Prop :=
  u.records ≤ cap.records ∧ u.rows ≤ cap.rows ∧ u.slots ≤ cap.slots

def State.extend (s : State) (xs : List Selected) : State :=
  ⟨s.used.add xs, xs.reverse ++ s.reversed⟩

/-- A single original block, including physical columns and their exact
logical projection. Bounds and complete storage come from RecordAt. -/
def Binds (limits : Limits) (schema : Schema) (input : KBytes) (b : FileBlock) (x : Selected) : Prop :=
  ∃ w : RecordAt limits schema input b.offset,
    Extents w ∧ x.next = b.endOffset ∧ x.slots = w.stop.slots ∧
      ∃ p, w.Physical p ∧ Arrow.RecursiveSchema.Batch.Rows.ProjectionWire p x.observation

def Ordered (limits : Limits) (schema : Schema) (input : KBytes)
    (bs : List FileBlock) (xs : List Selected) : Prop :=
  List.Forall₂ (Binds limits schema input) bs xs

/-- The converse requires structural evidence at each original offset.
It need not assume extent agreement, semantic admission or cumulative bounds. -/
def Framed (limits : Limits) (schema : Schema) (input : KBytes) (bs : List FileBlock) : Prop :=
  ∀ b ∈ bs, Nonempty (RecordAt limits schema input b.offset)

/-- First failing check. Source errors retain the exact native cause.
The row and slot cases require independent admission of the candidate. -/
inductive Refusal (limits : Limits) (cap : Counts) (schema : Schema) (input : KBytes)
    (u : Counts) (b : FileBlock) : Cause → Prop where
  | records : cap.records ≤ u.records → Refusal limits cap schema input u b .records
  | source {e} : u.records < cap.records → readBlock limits schema input b = .error e →
      Refusal limits cap schema input u b (.source e)
  | rows {x} : u.records < cap.records → Binds limits schema input b x →
      cap.rows < u.rows + x.observation.rowCount → Refusal limits cap schema input u b .rows
  | slots {x} : u.records < cap.records → Binds limits schema input b x →
      u.rows + x.observation.rowCount ≤ cap.rows → cap.slots < u.slots + x.slots →
      Refusal limits cap schema input u b .slots

/-- End of the last complete frame, or the supplied schema end for no records. -/
def cursor (start : Nat) (xs : List Selected) : Nat :=
  xs.foldl (fun _ x => x.next) start

end Silmaril.Formats.Feather.V2.Recursive.File.Traversal
