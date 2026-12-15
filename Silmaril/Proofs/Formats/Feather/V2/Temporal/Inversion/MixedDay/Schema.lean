module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Day.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.MixedDay

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.MixedDay (Storage)
open Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay

variable {limits : Limits} {s : KBytes} {storage : List MixedFlat.Timestamp.Field}

-- Invert each entry at its actual vector offset. The DAY proof recovers
-- an explicit zero in the unit slot. An omitted unit means MILLISECOND.
private theorem mixed_field {i : Nat} {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field}
    (wf : s.wf = true) (binding : Storage f g)
    (read : (do fieldWith s (← target s i) (readSchemaFieldType s) SchemaReader.Field.mk) = .ok f) :
    FieldAt s i f := by
  cases binding with
  | mixed h =>
    obtain ⟨w⟩ := field_at wf (by cases h <;> simp) read
    exact .mixed w
  | day =>
    obtain ⟨w⟩ := Day.day_field wf read
    exact .day w

private theorem schema_at {t : Table} {sch : SchemaReader.Schema} (wf : s.wf = true)
    (little : sch.endianness = .little) (supported : List.Forall₂ Storage sch.fields storage)
    (read : normalizedSchema limits s t = .ok sch) : Nonempty (SchemaAt limits s (layout t) sch) := by
  obtain ⟨⟨endian, fields⟩, hdr, h⟩ := bind_ok read
  cases Except.ok.inj h
  obtain ⟨⟨_, first, count⟩, desc, h⟩ := bind_ok hdr
  obtain ⟨_, fs, h⟩ := bind_ok h
  cases Except.ok.inj h
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok desc
  obtain ⟨code, codeRead, h⟩ := bind_ok h
  obtain ⟨_, order, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, vec, h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i cap
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  obtain ⟨⟨⟩, features, h⟩ := bind_ok h
  cases Except.ok.inj h
  have zero : code = 0 := by
    change endian = .little at little
    rw [little] at order
    unfold readSchemaEndianness at order
    split at order <;> first | rfl | cases Except.ok.inj order | contradiction
  subst code
  have entries := mapped fs
  have size : count = fields.length := by simpa using entries.length_eq
  subst count
  refine ⟨⟨first, shape slots, number codeRead, little, elements vec, Nat.le_of_not_gt cap,
    empty custom, empty features, ?_⟩⟩
  refine List.forall₂_iff_get.mpr ⟨entries.length_eq, fun j hj hf => ?_⟩
  exact mixed_field wf (supported.get hf (supported.length_eq ▸ hf)) (entries.get hj hf)

public theorem schema_message {sch : SchemaReader.Schema}
    (little : sch.endianness = .little) (supported : List.Forall₂ Storage sch.fields storage)
    (read : SchemaReader.readMessage limits s = .ok sch) : SchemaMessage limits s sch := by
  obtain ⟨⟨tag, payload, len⟩, head, h⟩ := bind_ok read
  dsimp only at h
  split at h <;> try contradiction
  rename_i kind
  split at h <;> try contradiction
  rename_i size
  rw [not_not.mp kind, not_not.mp size] at head
  obtain ⟨msg, eq⟩ := message head
  exact ⟨msg, eq.symm ▸ schema_at msg.header.source little supported h⟩

public theorem footer {f : SchemaReader.FileFooter} (little : f.schema.endianness = .little)
    (supported : List.Forall₂ Storage f.schema.fields storage)
    (read : SchemaReader.readFileFooter limits s = .ok f) : Nonempty (FooterAt limits s f) := by
  obtain ⟨⟨sch, blocks⟩, parsed, h⟩ := bind_ok read
  cases Except.ok.inj h
  obtain ⟨root, tableRead, h⟩ := bind_ok parsed
  obtain ⟨⟨⟩, dict, h⟩ := bind_ok h
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  obtain ⟨_, ref, h⟩ := bind_ok h
  obtain ⟨_, addr, h⟩ := bind_ok h
  obtain ⟨payload, payloadRead, h⟩ := bind_ok h
  obtain ⟨_, schemaRead, h⟩ := bind_ok h
  obtain ⟨_, blockRead, h⟩ := bind_ok h
  cases Except.ok.inj h
  have head := footer_root tableRead (empty custom)
  obtain ⟨rfl, child⟩ := table_at payloadRead
  rw [required addr] at ref
  obtain ⟨fields⟩ := schema_at head.source little supported schemaRead
  obtain ⟨⟨first, count⟩, vec, h⟩ := bind_ok blockRead
  dsimp only at h
  split at h <;> try contradiction
  rename_i cap
  have entries := mapped h
  have size : count = blocks.length := by simpa using entries.length_eq
  subst count
  exact ⟨⟨layout root, layout payload, first, head, link ref (table_inside child), child, fields,
    empty dict, elements vec, Nat.le_of_not_gt cap, List.Forall₂.imp (fun _ _ e => block_at e) entries⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.MixedDay
