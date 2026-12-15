module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal.Metadata
open Silmaril.Formats.Feather.V1.FlatBuffers

variable {limits : Limits} {s : KBytes} {t : Table} {i tag : Nat}

private theorem string_bytes {bs : ByteArray} {name : String} (h : String.fromUTF8? bs = some name) :
    name.toByteArray = bs := by
  unfold String.fromUTF8? at h
  split at h <;> try contradiction
  cases Option.some.inj h
  rfl

private theorem text {value : Option String} (wf : s.wf = true)
    (h : optionalString s t i = .ok value) : TextAt s (layout t) i value := by
  obtain ⟨addr, ref, h⟩ := bind_ok h
  cases addr with
  | none => cases Except.ok.inj h; exact .absent (.absent (missing ref))
  | some pos =>
    cases str : stringAt s pos <;> simp [Option.mapM, str] at h
    subst value
    obtain ⟨⟨first, count⟩, span, str⟩ := bind_ok str
    obtain ⟨_, size, span⟩ := bind_ok span
    obtain ⟨⟨⟩, bounds, span⟩ := bind_ok span
    obtain ⟨_, nul, span⟩ := bind_ok span
    obtain ⟨⟨⟩, zero, span⟩ := bind_ok span
    cases Except.ok.inj span
    have endByte := beq_iff_eq.mp (checked zero)
    rw [endByte] at nul
    have fits : pos % 4 = 0 ∧ pos + 4 + count < s.len := by simpa using checked bounds
    dsimp only at str
    split at str <;> try contradiction
    rename_i name eq
    cases Except.ok.inj str
    have len : (s.slice (pos + 4) count).toByteArray.size = count := by
      have valid := KBytes.wf_slice _ _ _ wf fits.2.le
      change (s.slice (pos + 4) count).toList.length = count
      rw [KBytes.length_toList _ valid, KBytes.len_slice]
    apply TextAt.present _ (link ref (by omega)) fits.1
    all_goals simp only [← String.size_toByteArray, string_bytes eq, len]
    · exact word size
    · exact fits.2
    · exact word nul

private theorem boolean {b : Bool} (h : bool s t i = .ok b) :
    ScalarField s (layout t) i 1 (if b then 1 else 0) := by
  obtain ⟨raw, val, h⟩ := bind_ok h
  obtain ⟨⟨⟩, cap, h⟩ := bind_ok h
  have small := of_decide_eq_true (checked cap)
  cases Except.ok.inj h
  rcases (show raw = 0 ∨ raw = 1 by omega) with rfl | rfl <;> exact number val

private theorem unit_code {p code : Option Nat} (loc : slot s t 0 2 = .ok p)
    (h : p.mapM (fun addr => uint s addr 2) = .ok code) :
    ScalarField s (layout t) 0 2 (code.getD 0) := by
  cases p with
  | none => cases Except.ok.inj h; exact .default (at_slot loc)
  | some addr =>
    cases eq : uint s addr 2 <;> simp [Option.mapM, eq] at h
    subst code
    exact stored loc eq

private theorem primitive {ty : FieldType} (h : primitiveFieldType s tag t = .ok ty) :
    TypeAt s (layout t) tag (.primitive ty) := by
  unfold primitiveFieldType at h
  split at h
  · obtain ⟨⟨⟩, int, h⟩ := bind_ok h
    cases Except.ok.inj h
    obtain ⟨⟨⟩, slots, int⟩ := bind_ok int
    obtain ⟨width, size, int⟩ := bind_ok int
    obtain ⟨signed, sign, int⟩ := bind_ok int
    obtain ⟨⟨⟩, _, int⟩ := bind_ok int
    have ok : width = 32 ∧ signed = true := by
      split at int <;> try contradiction
      rename_i ok
      simpa using ok
    obtain ⟨rfl, rfl⟩ := ok
    exact .int32 (shape slots) (number size) (boolean sign)
  · obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
    cases Except.ok.inj h
    exact .utf8 (Nat.eq_zero_of_le_zero (shape slots))
  · contradiction

private theorem type_at {ty : SchemaReader.FieldType} (wf : s.wf = true)
    (supported : ∀ d, ty ≠ .date d) (h : readSchemaFieldType s tag t = .ok ty) :
    TypeAt s (layout t) tag ty := by
  unfold readSchemaFieldType at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact (supported _ (Except.ok.inj h).symm).elim
  split at h
  · subst tag
    obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
    obtain ⟨_, loc, h⟩ := bind_ok h
    obtain ⟨_, val, h⟩ := bind_ok h
    obtain ⟨_, unit, h⟩ := bind_ok h
    obtain ⟨_, annotation, h⟩ := bind_ok h
    cases Except.ok.inj h
    have code := unit_code loc val
    rw [(SchemaReader.TimestampUnit.normalize_eq_ok_iff ..).mp unit] at code
    exact .timestamp (shape slots) code (text wf annotation)
  · obtain ⟨_, prim, h⟩ := bind_ok h
    cases Except.ok.inj h
    exact primitive prim

private theorem field_at {f : SchemaReader.Field} (wf : s.wf = true)
    (supported : ∀ d, f.type ≠ .date d)
    (read : (do fieldWith s (← target s i) (readSchemaFieldType s) SchemaReader.Field.mk) = .ok f) :
    Nonempty (FieldAt s i f) := by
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
  obtain ⟨name, nameRead, nameEq⟩ := bind_ok label
  obtain ⟨rfl, fieldAt⟩ := table_at ft
  obtain ⟨rfl, typeAt⟩ := table_at pt
  rw [required addr] at ref
  exact ⟨⟨layout field, layout payload, kind, name, forward offset (table_inside fieldAt), fieldAt,
    shape slots, text wf nameRead, Except.ok.inj nameEq, boolean nullable, number tagRead,
    link ref (table_inside typeAt), typeAt, type_at wf supported ty, no_table dict, empty children,
    empty custom⟩⟩

private theorem schema_at {sch : SchemaReader.Schema} (wf : s.wf = true)
    (little : sch.endianness = .little) (supported : ∀ f ∈ sch.fields, ∀ d, f.type ≠ .date d)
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
  exact field_at wf (supported _ (List.get_mem ..)) (entries.get hj hf)

public theorem schema_message {sch : SchemaReader.Schema}
    (little : sch.endianness = .little) (supported : ∀ f ∈ sch.fields, ∀ d, f.type ≠ .date d)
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

private theorem block_at {block : FileBlock} (h : readFileBlock s i = .ok block) :
    BlockAt s i block := by
  obtain ⟨_, offset, h⟩ := bind_ok h
  obtain ⟨_, length, h⟩ := bind_ok h
  obtain ⟨⟨⟩, signed, h⟩ := bind_ok h
  obtain ⟨_, body, h⟩ := bind_ok h
  cases Except.ok.inj h
  exact ⟨long offset, word length, of_decide_eq_true (checked signed), long body⟩

private theorem footer_root (h : fileFooterTable limits s = .ok t)
    (custom : EmptyVector s (layout t) 4 4) : RootAt limits s (layout t) := by
  unfold fileFooterTable at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i wf
  split at h <;> try contradiction
  rename_i bound
  obtain ⟨_, offset, h⟩ := bind_ok h
  obtain ⟨_, root, h⟩ := bind_ok h
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
  obtain ⟨_, version, h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i v5
  cases Except.ok.inj h
  obtain ⟨rfl, value⟩ := table_at root
  rw [not_not.mp v5] at version
  exact ⟨by simpa using wf, by omega, forward offset (table_inside value), value, shape slots,
    number version, custom⟩

public theorem footer {f : SchemaReader.FileFooter} (little : f.schema.endianness = .little)
    (supported : ∀ field ∈ f.schema.fields, ∀ d, field.type ≠ .date d)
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

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion
