module

public import Silmaril.Formats.Feather.V2.Decimal128.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Inversion
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Decimal128
open Temporal Temporal.Inversion

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem field_at {i pos : Nat} (wf : s.wf = true) (offset : target s i = .ok pos)
    (h : fieldWith s pos (readType s)
      (fun name nullable params => (nullable, Field.mk name params)) =
      .ok (true, f)) : Nonempty (FieldAt s i f) := by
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
  unfold readType at ty
  split at ty <;> try contradiction
  rename_i tag
  rw [not_not.mp tag] at tagRead
  obtain ⟨⟨⟩, small, ty⟩ := bind_ok ty
  obtain ⟨p, hp, ty⟩ := bind_ok ty
  obtain ⟨scale, hs, ty⟩ := bind_ok ty
  obtain ⟨_, posRead, ty⟩ := bind_ok ty
  obtain ⟨width, valueRead, ty⟩ := bind_ok ty
  have params := (normalize_iff ..).mp ty
  exact ⟨⟨layout field, layout payload, labelText, forward offset (table_inside fieldAt), fieldAt,
    shape slots, text wf nameRead, Except.ok.inj nameEq, boolean nullable, number tagRead,
    link ref (table_inside typeAt), typeAt, shape small, p, scale, width,
    number hp, number hs, Time.optional_at posRead valueRead,
    params, no_table dict, empty children, empty custom⟩⟩

private theorem schema_at {t : Table} (wf : s.wf = true) (read : readField limits s t = .ok f) :
    Nonempty (SchemaAt limits s (layout t) f) := by
  obtain ⟨⟨_, first, count⟩, hdr, h⟩ := bind_ok read
  dsimp only at h
  split at h <;> try contradiction
  rename_i single
  have := not_not.mp single
  subst count
  obtain ⟨_, offset, h⟩ := bind_ok h
  obtain ⟨⟨nullable, field⟩, detail, h⟩ := bind_ok h
  cases nullable <;> try contradiction
  cases Except.ok.inj h
  obtain ⟨entry⟩ := field_at wf offset detail
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok hdr
  obtain ⟨code, codeRead, h⟩ := bind_ok h
  obtain ⟨_, order, h⟩ := bind_ok h
  dsimp only at order
  have zero : code = 0 := by split at order <;> first | assumption | contradiction
  rw [zero] at codeRead
  obtain ⟨⟨_, _⟩, vec, h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i cap
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  obtain ⟨⟨⟩, features, h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨⟨first, shape slots, number codeRead, elements vec, Nat.le_of_not_gt cap,
    empty custom, empty features, entry⟩⟩

public theorem schema_iff : readSchema limits s = .ok f ↔ SchemaMessage limits s f := by
  refine ⟨fun read => ?_, read_schema⟩
  obtain ⟨⟨tag, payload, len⟩, head, h⟩ := bind_ok read
  dsimp only at h
  split at h <;> try contradiction
  rename_i kind
  split at h <;> try contradiction
  rename_i size
  rw [not_not.mp kind, not_not.mp size] at head
  obtain ⟨msg, eq⟩ := message head
  exact ⟨msg, eq.symm ▸ schema_at msg.header.source h⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128
