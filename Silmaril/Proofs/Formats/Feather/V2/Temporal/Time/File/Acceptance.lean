module

public import Silmaril.Formats.Feather.V2.Temporal.Time.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Read
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Record
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File

open Silmaril.Formats Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Time (Counts Valid)
open Silmaril.Formats.Feather.V2.Temporal.Time.File

variable {limits : Arrow.ObservationLimits} {input : KBytes} {ix : Index}
  {i : Nat} {b : Arrow.FileBlock} {xs : Counts} {bs : List Counts}

/-- Uniqueness uses only physical bytes, even when a present tick is invalid. -/
private theorem unique_block {ipc : Arrow.Limits} {u : Time.TimeUnit} {ys : Counts}
    (a : BlockAt ipc input u b xs) (z : BlockAt ipc input u b ys) : xs = ys := by
  obtain ⟨_, ⟨r⟩⟩ := a
  obtain ⟨_, ⟨s⟩⟩ := z
  have descs := Except.ok.inj ((Metadata.read_record r.metadata).symm.trans (Metadata.read_record s.metadata))
  simp [Time.record] at descs
  have slots := r.payload.slots
  rw [descs.1, descs.2.2.1, descs.2.2.2] at slots
  exact Time.unique_slots slots s.payload.slots

private theorem unique_batches {blocks : List Arrow.FileBlock} {cs : List Counts}
    (a : List.Forall₂ (BlockAt limits.ipc input ix.field.unit) blocks bs)
    (z : List.Forall₂ (BlockAt limits.ipc input ix.field.unit) blocks cs) : bs = cs := by
  induction a generalizing cs with
  | nil => cases z; rfl
  | cons x _ ih =>
    cases z with
    | cons y rest => rw [unique_block x y, ih rest]

public theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits.ipc input ix.field.unit b xs) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits xs.length ∧ Valid ix.field.unit xs := by
  constructor
  · rintro ⟨y, read⟩
    obtain ⟨_, observed, rest⟩ := (indexed_iff w pos).mp read
    rwa [unique_block observed r] at rest
  · exact fun rest => ⟨⟨ix.field, xs⟩, (indexed_iff w pos).mpr ⟨rfl, r, rest⟩⟩

public theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records limits.ipc input ix bs) :
    (∃ out, read limits input = .ok out) ↔ Budget limits (total bs) ∧ ∀ xs ∈ bs, Valid ix.field.unit xs := by
  constructor
  · rintro ⟨out, h⟩
    obtain ⟨_, observed, rest⟩ := (whole_iff w out).mp h
    rwa [unique_batches observed rs] at rest
  · exact fun rest => ⟨⟨ix.field, bs⟩, (whole_iff w _).mpr ⟨rfl, rs, rest⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File
