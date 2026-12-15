module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Size
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema

/-! The one-field V5 Timestamp uses the same Message, Schema vector and UTF-8
name as Int32. The type table starts at byte 108. Its optional reference at
116 points just past the name fragment, which starts at 72 and pads to eight
bytes. The unit slot is present even for seconds (code zero). -/

public section

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.TimestampSchema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter.Wire
open Silmaril.Formats.Arrow.TimestampStream.Writer.Internal
open Silmaril.Numeric.Timestamp (TickUnit)
open Record (At)
open Int32Schema (split_words nameBytes read_name schemaHead)

variable {s : KBytes}

private theorem timestampType_length (unit : TickUnit) (offset : Option Nat) :
    (timestampType unit offset).len = 20 := by
  simp [timestampType, words, Writer.emitWords_length]

private theorem fieldFragment_length (name : String) (nullable : Bool)
    (unit : TickUnit) (offset : Option Nat) :
    (fieldFragment name nullable 10 (timestampType unit offset)).len = nameFragmentSize name := by
  have nameSize : name.toByteArray.data.toList.length = name.utf8ByteSize := rfl
  simp only [nameFragmentSize, fieldFragment, pad, words, Writer.emitWords_length,
    append_length, zeros_length, timestampType_length, List.length_cons, List.length_nil,
    List.length_map, nameSize]
  have size : 4 * 7 + (20 + (4 * 1 + (1 * name.utf8ByteSize + 1))) = 53 + name.utf8ByteSize := by omega
  rw [size]

private theorem utcString_length : utcString.len = 8 := by
  simp [utcString, words, Writer.emitWords_length]

private theorem timestampField_length (binding : TimestampBatch.Binding) :
    (timestampField binding).len =
      nameFragmentSize binding.name + (if binding.metadata.timezone == some "UTC" then 8 else 0) := by
  simp only [timestampField, append_length, fieldFragment_length]
  split
  · simp [utcString_length]
  · rfl

theorem schemaMetadata_size (binding : TimestampBatch.Binding) :
    (schemaMetadata binding).len = schemaSize binding := by
  simp only [schemaMetadata, schemaSize, messagePrefix, schemaPayloadOf, fieldOffsets,
    words, longs, Writer.emitWords_length, append_length, zeros_length, timestampField_length,
    List.length_cons, List.length_nil, List.foldr_cons, List.foldr_nil]
  change 48 + (24 + (0 + ((_ + _) + 0))) = _
  omega

private def normalized : TickUnit → SchemaReader.TimestampUnit
  | .second => .second
  | .millisecond => .millisecond
  | .microsecond => .microsecond
  | .nanosecond => .nanosecond

private theorem utc_at {pos : Nat} (wf : s.wf = true) (signed : s.len < 2^31)
    (aligned : pos % 4 = 0) (within : pos + 8 ≤ s.len) (utc : At s pos utcString) :
    stringAt s pos = .ok "UTC" := by
  let text := words [(nameBytes "UTC").len] ++ (nameBytes "UTC" ++ KBytes.zeros 1)
  have same : utcString ≈ text := KBytes.toByteArray_eq_iff.mp (by decide +kernel)
  apply read_name "UTC" wf aligned within signed
  intro off w v positive read
  apply utc off w v positive
  rw [KBytes.readLE_congr (by decide +kernel) (by decide +kernel) same]
  exact read

private def stamp : Table := ⟨108, 120, 100, 2⟩
private def stampHead (unit : TickUnit) (zoned : Bool) :=
  [halfwords 8 12, halfwords 4 (if zoned then 8 else 0), 8, unitCode unit]

private theorem stamp_read (unit : TickUnit) (off : Option Nat)
    (h : At s 100 (timestampType unit off)) (fits : 120 ≤ s.len)
    (zone : ∀ delta, off = some delta →
      4 ≤ delta ∧ delta < 2^31 ∧ stringAt s (116 + delta) = .ok "UTC") :
    table s 108 = .ok stamp ∧
      readSchemaFieldType s 10 stamp =
        .ok (.timestamp (normalized unit) (off.map fun _ => "UTC")) := by
  have parts := split_words (xs := stampHead unit off.isSome) (ys := [off.getD 0]) h
  have prefixHead : At s 100 (words (stampHead unit off.isSome)) := parts.left
  have offset : At s 116 (words [off.getD 0]) := by
    simpa [stampHead, words, Writer.emitWords_length] using parts.right
  have head (z : Bool) (p : At s 100 (words (stampHead unit z))) :
      table s 108 = .ok stamp ∧ uint s 104 2 = .ok 4 ∧
      uint s 106 2 = .ok (if z then 8 else 0) ∧ uint s 112 2 = .ok (unitCode unit) := by
    have back := p.get 8 4 8 (by cases unit <;> cases z <;> decide +kernel)
    have vt := p.get 0 2 8 (by cases unit <;> cases z <;> decide +kernel)
    have obj := p.get 2 2 12 (by cases unit <;> cases z <;> decide +kernel)
    refine ⟨?_, p.get 4 2 4 (by cases unit <;> cases z <;> decide +kernel),
      p.get 6 2 _ (by cases unit <;> cases z <;> decide +kernel),
      p.get 12 2 _ (by cases unit <;> cases z <;> decide +kernel)⟩
    simp only [Nat.reduceAdd] at back vt obj
    simp (disch := omega) [table, stamp, back, vt, obj, check, ite_eq_left, bind, Except.bind,
      pure, Except.pure]
  obtain ⟨tbl, unitSlot, zoneSlot, code⟩ := head _ prefixHead
  have norm : SchemaReader.TimestampUnit.normalize (some (unitCode unit)) = .ok (normalized unit) := by
    cases unit <;> rfl
  refine ⟨tbl, ?_⟩
  have tz : optionalString s stamp 1 = .ok (off.map fun _ => "UTC") := by
    cases off with
    | none =>
      simp [optionalString, stamp, reference, slot, zoneSlot, bind, Except.bind, pure, Except.pure]
    | some delta =>
      obtain ⟨lo, hi, text⟩ := zone delta rfl
      have word : uint s 116 4 = .ok delta := offset.word 0 (by simp) (by simp; omega)
      simp [optionalString, stamp, reference, slot, zoneSlot, target, word, lo, hi, text,
        check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  unfold stamp at tz
  simp [readSchemaFieldType, tableShape, slot, stamp, unitSlot, code, norm, tz,
    check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private def fieldHead (n : Bool) :=
  words [halfwords 12 16, halfwords 4 8, halfwords 9 12, 12, 32, (if n then 1 else 0) + 2560, 12]

private theorem field_read (b : TimestampBatch.Binding)
    (supported : b.metadata.timezone = none ∨ b.metadata.timezone = some "UTC")
    (wf : s.wf = true) (signed : s.len < 2^31) (len : s.len = schemaSize b)
    (h : At s 72 (timestampField b)) :
    fieldWith s 84 (readSchemaFieldType s) SchemaReader.Field.mk =
      .ok ⟨b.name, b.nullable, .timestamp (normalized b.metadata.unit) b.metadata.timezone⟩ := by
  let off := if b.metadata.timezone == some "UTC" then some (nameFragmentSize b.name - 44) else none
  let frag := fieldFragment b.name b.nullable 10 (timestampType b.metadata.unit off)
  change At s 72 (frag ++ (if b.metadata.timezone == some "UTC" then utcString else KBytes.empty)) at h
  have size : frag.len = nameFragmentSize b.name := fieldFragment_length ..
  have minSize : 53 + b.name.utf8ByteSize ≤ nameFragmentSize b.name := by
    simp [nameFragmentSize]
  have enough : 72 + nameFragmentSize b.name ≤ s.len := by rw [len]; unfold schemaSize; omega
  have zone (delta : Nat) (present : off = some delta) :
      4 ≤ delta ∧ delta < 2^31 ∧ stringAt s (116 + delta) = .ok "UTC" := by
    unfold off at present
    split at present <;> try contradiction
    rename_i utc
    have eq := Option.some.inj present
    have loc : 116 + delta = 72 + nameFragmentSize b.name := by omega
    have fits : 116 + delta + 8 ≤ s.len := by rw [loc, len, schemaSize, ite_eq_left utc]; omega
    have aligned : nameFragmentSize b.name % 8 = 0 := Writer.padding_aligned _
    refine ⟨by omega, by omega, utc_at wf signed (by omega) fits ?_⟩
    simpa only [size, ite_eq_left utc, loc] using h.right
  have tagZone : off.map (fun _ => "UTC") = b.metadata.timezone := by
    rcases supported with absent | utc
    · simp [off, absent]
    · simp [off, utc]
  have raw := h.left
  change At s 72 (pad (fieldHead b.nullable ++ (timestampType b.metadata.unit off ++
    (words [(nameBytes b.name).len] ++ (nameBytes b.name ++ KBytes.zeros 1))))) at raw
  have f : At s 72 (fieldHead b.nullable) := raw.left.left
  have flen : (fieldHead b.nullable).len = 28 := by simp [fieldHead, words, Writer.emitWords_length]
  have typ : At s 100 (timestampType b.metadata.unit off) := by
    simpa only [flen, Nat.reduceAdd] using raw.left.right.left
  have name : At s 120 (words [(nameBytes b.name).len] ++ (nameBytes b.name ++ KBytes.zeros 1)) := by
    simpa only [flen, timestampType_length, Nat.reduceAdd] using raw.left.right.right
  have text := read_name b.name wf (by decide) (by omega) signed name
  obtain ⟨tbl, stampType⟩ := stamp_read _ _ typ (by omega) zone
  rw [tagZone] at stampType
  generalize b.nullable = n at f ⊢
  have back := f.get 12 4 12 (by cases n <;> decide +kernel)
  have vt := f.get 0 2 12 (by cases n <;> decide +kernel)
  have obj := f.get 2 2 16 (by cases n <;> decide +kernel)
  have s0 := f.get 4 2 4 (by cases n <;> decide +kernel)
  have s1 := f.get 6 2 8 (by cases n <;> decide +kernel)
  have s2 := f.get 8 2 9 (by cases n <;> decide +kernel)
  have s3 := f.get 10 2 12 (by cases n <;> decide +kernel)
  have nm := f.get 16 4 32 (by cases n <;> decide +kernel)
  have null := f.get 20 1 (if n then 1 else 0) (by cases n <;> decide +kernel)
  have tag := f.get 21 1 10 (by cases n <;> decide +kernel)
  have ref := f.get 24 4 12 (by cases n <;> decide +kernel)
  simp only [Nat.reduceAdd] at back vt obj s0 s1 s2 s3 nm null tag ref
  have ft : table s 84 = .ok ⟨84, 100, 72, 4⟩ := by
    simp (disch := omega) [table, back, vt, obj, check, ite_eq_left, bind, Except.bind, pure, Except.pure]
  cases n <;>
    simp [fieldWith, ft, tbl, tableShape, string, optionalString, text, reference, target,
      require, Silmaril.Formats.Arrow.bool, scalar, slot, noTable, emptyVector, vector, stampType,
      check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
      s0, s1, s2, s3, nm, null, tag, ref]

theorem schemaMetadata_wf (b : TimestampBatch.Binding) : (schemaMetadata b).wf = true := by
  have zone : (if b.metadata.timezone == some "UTC" then utcString else KBytes.empty).wf = true := by
    split <;> decide +kernel
  simp only [schemaMetadata, schemaPayloadOf, List.foldr_cons, List.foldr_nil, timestampField,
    messagePrefix, fieldFragment, timestampType, pad, words, longs]
  repeat first | exact zone | exact Writer.emitWords_wf _ _ | apply KBytes.wf_append | rfl

private theorem read_schema {limits : Limits} {b : TimestampBatch.Binding}
    (supported : b.metadata.timezone = none ∨ b.metadata.timezone = some "UTC")
    (fields : 0 < limits.fields) (signed : schemaSize b < 2^31)
    (cap : schemaSize b ≤ limits.metadataBytes)
    (wf : s.wf = true) (len : s.len = schemaSize b) (h : At s 0 (schemaMetadata b)) :
    SchemaReader.readMessage limits s =
      .ok ⟨.little, [⟨b.name, b.nullable, .timestamp
        (match b.metadata.unit with
        | .second => .second
        | .millisecond => .millisecond
        | .microsecond => .microsecond
        | .nanosecond => .nanosecond) b.metadata.timezone⟩]⟩ := by
  have fits : 72 ≤ s.len := by rw [len, schemaSize]; omega
  have raw : At s 48 (schemaPayloadOf [timestampField b]) := h.right
  simp only [schemaPayloadOf, fieldOffsets, List.length_cons, List.length_nil, List.foldr_cons,
    List.foldr_nil, Nat.reduceAdd, Nat.reduceMul, show Writer.padding 24 = 0 by decide, Nat.reduceSub] at raw
  have payload : At s 48 (words (schemaHead ++ [1, 16]) ++
      (KBytes.zeros 0 ++ (timestampField b ++ KBytes.empty))) := raw
  have vec := split_words payload.left
  have counts : At s 64 (words [1, 16]) := vec.right
  have count : uint s 64 4 = .ok 1 := counts.get 0 4 1 (by decide +kernel)
  have ref : uint s 68 4 = .ok 16 := counts.get 4 4 16 (by decide +kernel)
  have pick : target s 68 = .ok 84 := by
    simp [target, ref, check, bind, Except.bind, pure, Except.pure]
  have msg := Int32Schema.message limits wf (by rwa [len]) (by omega) h.left vec.left
  have start := Int32Schema.vector_start limits 1 fits fields vec.left count
  have fld := field_read b supported wf (by rwa [len]) len payload.right.right.left
  unfold SchemaReader.readMessage
  rw [msg]
  simp [normalizedSchema, schemaWith, start, List.range_succ, pick, fld, normalized,
    bind, Except.bind, pure, Except.pure]

theorem readSchema_timestamp {limits : Limits} {b : TimestampBatch.Binding}
    (supported : b.metadata.timezone = none ∨ b.metadata.timezone = some "UTC")
    (fields : 0 < limits.fields) (signed : schemaSize b < 2^31)
    (cap : schemaSize b ≤ limits.metadataBytes) :
    let bytes := schemaMetadata b
    SchemaReader.readMessage limits (bytes.slice 0 bytes.len) =
      .ok ⟨.little, [⟨b.name, b.nullable, .timestamp
        (match b.metadata.unit with
        | .second => .second
        | .millisecond => .millisecond
        | .microsecond => .microsecond
        | .nanosecond => .nanosecond) b.metadata.timezone⟩]⟩ := by
  let s := (schemaMetadata b).slice 0 (schemaMetadata b).len
  have wf : s.wf = true := KBytes.wf_slice _ _ _ (schemaMetadata_wf b) (by simp)
  have len : s.len = schemaSize b := (KBytes.len_slice _ _ _).trans (schemaMetadata_size b)
  exact read_schema supported fields signed cap wf len (At.slice (schemaMetadata_wf b))

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.TimestampSchema
