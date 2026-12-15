module

public import Silmaril.Formats.Feather.V2.Decimal128.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Read
import Silmaril.Formats.Feather.V2.Decimal128.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.File

open Silmaril.Formats Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Decimal128 (Coefficients)
open Silmaril.Formats.Feather.V2.Decimal128.File

variable {limits : Arrow.ObservationLimits} {input : KBytes} {ix : Index}
  {i : Nat} {b : Arrow.FileBlock} {xs : Coefficients} {bs : List Coefficients}

/-- The metadata fixes the descriptors. Both witnesses recover their
slots from the same original body, independent of file-wide limits. -/
private theorem unique_block {ipc : Arrow.Limits} {ys : Coefficients}
    (a : BlockAt ipc input b xs) (z : BlockAt ipc input b ys) : xs = ys := by
  obtain ⟨_, ⟨r⟩⟩ := a
  obtain ⟨_, ⟨s⟩⟩ := z
  have msg := Except.ok.inj ((Metadata.read_record r.metadata).symm.trans (Metadata.read_record s.metadata))
  have eq := Arrow.MessageHeader.recordBatch.inj (congrArg Arrow.Message.header msg)
  have h := Decimal128.read_body r
  rw [eq] at h
  exact Except.ok.inj (h.symm.trans (Decimal128.read_body s))

private theorem unique_batches {blocks : List Arrow.FileBlock} {cs : List Coefficients}
    (a : List.Forall₂ (BlockAt limits.ipc input) blocks bs)
    (z : List.Forall₂ (BlockAt limits.ipc input) blocks cs) : bs = cs := by
  induction a generalizing cs with
  | nil => cases z; rfl
  | cons x _ ih =>
    cases z with
    | cons y rest => rw [unique_block x y, ih rest]

variable {mode : Mode}

public theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits.ipc input b xs) :
    (∃ y, readAt mode limits input i = .ok (some y)) ↔ Budget limits xs.length ∧ mode.Accepts ix.field xs := by
  constructor
  · rintro ⟨y, read⟩
    obtain ⟨_, observed, rest⟩ := (indexed_iff w pos).mp read
    rwa [unique_block observed r] at rest
  · exact fun rest => ⟨⟨ix.field, xs⟩, (indexed_iff w pos).mpr ⟨rfl, r, rest⟩⟩

public theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records limits.ipc input ix bs) :
    (∃ out, read mode limits input = .ok out) ↔ Budget limits (total bs) ∧ ∀ xs ∈ bs, mode.Accepts ix.field xs := by
  constructor
  · rintro ⟨out, h⟩
    obtain ⟨_, observed, rest⟩ := (whole_iff w out).mp h
    rwa [unique_batches observed rs] at rest
  · exact fun rest => ⟨⟨ix.field, bs⟩, (whole_iff w _).mpr ⟨rfl, rs, rest⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.File
