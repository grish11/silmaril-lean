module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Schema
import Silmaril.Formats.Arrow.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Day

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Day

variable {s : KBytes} {limits : Limits} {t : Table} {name : String}

-- The IDL default is 1. Recover a present slot and its two bytes,
-- since even a zero-valued ScalarField could have been omitted.
private theorem stored_day {tag : Nat} (h : readSchemaFieldType s tag t = .ok (.date .day)) :
    tag = 8 ∧ (layout t).slots ≤ 1 ∧
      ∃ pos, SlotAt s (layout t) 0 2 (some pos) ∧ s.readLE pos 2 = some 0 := by
  unfold readSchemaFieldType at h
  split at h
  · subst tag
    obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
    obtain ⟨addr, loc, h⟩ := bind_ok h
    obtain ⟨code, val, h⟩ := bind_ok h
    obtain ⟨_, unit, h⟩ := bind_ok h
    cases Except.ok.inj h
    have zero := (SchemaReader.DateUnit.normalize_eq_ok_iff ..).mp unit
    cases addr with
    | none => cases Except.ok.inj val; contradiction
    | some pos =>
      cases raw : uint s pos 2 <;> simp [Option.mapM, raw] at val
      subst code
      exact ⟨rfl, shape slots, pos, at_slot loc, (word raw).trans (congrArg some zero)⟩
  -- Neither the timestamp nor the primitive branch returns DATE.
  split at h
  · iterate 5 obtain ⟨_, _, h⟩ := bind_ok h
    cases Except.ok.inj h
  · obtain ⟨_, _, h⟩ := bind_ok h
    cases Except.ok.inj h

private theorem day_field {i : Nat} (wf : s.wf = true)
    (read : (do fieldWith s (← target s i) (readSchemaFieldType s) SchemaReader.Field.mk) =
      .ok ⟨name, true, .date .day⟩) : Nonempty (FieldAt s i name) := by
  obtain ⟨_, offset, h⟩ := bind_ok read
  obtain ⟨field, ft, h⟩ := bind_ok h
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
  obtain ⟨_, label, h⟩ := bind_ok h
  obtain ⟨_, nullable, h⟩ := bind_ok h
  obtain ⟨kind, tagRead, h⟩ := bind_ok h
  obtain ⟨⟨⟩, _, h⟩ := bind_ok h
  obtain ⟨_, ref, h⟩ := bind_ok h
  obtain ⟨_, addr, h⟩ := bind_ok h
  obtain ⟨payload, pt, h⟩ := bind_ok h
  obtain ⟨_, ty, h⟩ := bind_ok h
  obtain ⟨⟨⟩, dict, h⟩ := bind_ok h
  obtain ⟨⟨⟩, children, h⟩ := bind_ok h
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  cases Except.ok.inj h
  obtain ⟨labelText, nameRead, nameEq⟩ := bind_ok label
  obtain ⟨rfl, fieldAt⟩ := table_at ft
  obtain ⟨rfl, typeAt⟩ := table_at pt
  rw [required addr] at ref
  obtain ⟨rfl, small, pos, loc, day⟩ := stored_day ty
  exact ⟨⟨layout field, layout payload, labelText, forward offset (table_inside fieldAt), fieldAt,
    shape slots, text wf nameRead, Except.ok.inj nameEq, boolean nullable, number tagRead,
    link ref (table_inside typeAt), typeAt, small, pos, loc, day, no_table dict, empty children,
    empty custom⟩⟩

private theorem day_schema (wf : s.wf = true) (read : normalizedSchema limits s t = .ok (schema name)) :
    Nonempty (SchemaAt limits s (layout t) name) := by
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
    unfold readSchemaEndianness at order
    split at order <;> first | rfl | cases Except.ok.inj order | contradiction
  subst code
  have entries := mapped fs
  have size : count = 1 := by simpa using entries.length_eq
  subst count
  cases entries with
  | cons firstField _ =>
    obtain ⟨f⟩ := day_field wf firstField
    exact ⟨⟨first, shape slots, number codeRead, elements vec, Nat.le_of_not_gt cap,
      empty custom, empty features, f⟩⟩

public theorem schema_message (read : SchemaReader.readMessage limits s = .ok (schema name)) :
    SchemaMessage limits s name := by
  obtain ⟨⟨tag, payload, len⟩, head, h⟩ := bind_ok read
  dsimp only at h
  split at h <;> try contradiction
  rename_i kind
  split at h <;> try contradiction
  rename_i size
  rw [not_not.mp kind, not_not.mp size] at head
  obtain ⟨msg, eq⟩ := message head
  exact ⟨msg, eq.symm ▸ day_schema msg.header.source h⟩

public theorem footer {blocks : List FileBlock}
    (read : SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩) :
    Nonempty (FooterAt limits s name blocks) := by
  obtain ⟨⟨sch, bs⟩, parsed, h⟩ := bind_ok read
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
  obtain ⟨fields⟩ := day_schema head.source schemaRead
  obtain ⟨⟨first, count⟩, vec, h⟩ := bind_ok blockRead
  dsimp only at h
  split at h <;> try contradiction
  rename_i cap
  have entries := mapped h
  have size : count = blocks.length := by simpa using entries.length_eq
  subst count
  exact ⟨⟨layout root, layout payload, first, head, link ref (table_inside child), child, fields,
    empty dict, elements vec, Nat.le_of_not_gt cap, List.Forall₂.imp (fun _ _ e => block_at e) entries⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Day
