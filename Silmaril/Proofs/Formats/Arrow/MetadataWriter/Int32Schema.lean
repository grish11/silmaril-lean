module

public import Silmaril.Formats.Arrow.MetadataWriter.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Size

public section

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter Wire
open Record (At read_range)

variable {s : KBytes} {base : Nat}

private theorem bytes_at {part : KBytes} (h : At s base part) (wf : s.wf = true) (pw : part.wf = true)
    (within : base + part.len ≤ s.len) : (s.slice base part.len).toList = part.toList := by
  rw [KBytes.toList_slice s base _ wf within]
  have plen := KBytes.length_toList part pw
  have slen := KBytes.length_toList s wf
  have len : ((s.toList.drop base).take part.len).length = part.toList.length := by
    simp only [List.length_take, List.length_drop, slen, plen]; omega
  by_cases empty : part.len = 0
  · simp [empty, List.eq_nil_of_length_eq_zero (plen.trans empty)]
  have raw : part.readLE 0 part.len = some (KBytes.leVal part.toList) := by
    simp [KBytes.readLE_eq _ pw, ← plen]
  have read := h 0 _ _ (by omega) raw
  rw [Nat.add_zero, KBytes.readLE_eq _ wf, slen, ite_eq_left within, Option.some.injEq] at read
  rw [← KBytes.unpack_leVal ((s.toList.drop base).take part.len), len, read, KBytes.unpack_leVal]

private theorem split_words {xs ys : List Nat} (h : At s base (words (xs ++ ys))) :
    At s base (words xs ++ words ys) := by
  have same : (words (xs ++ ys)).toList = (words xs ++ words ys).toList := by
    change _ = (words xs).toList ++ (words ys).toList
    simp [words, Writer.emitWords_bytes]
  intro off w v pos read
  apply h off w v pos
  erw [KBytes.readLE_congr (Writer.emitWords_wf _ _)
    (KBytes.wf_append (Writer.emitWords_wf _ _) (Writer.emitWords_wf _ _)) same]
  exact read

private def nameBytes (name : String) := Writer.emitWords 1 (name.toByteArray.data.toList.map UInt8.toNat)

private theorem read_name (name : String) (wf : s.wf = true) (aligned : base % 4 = 0)
    (fits : base + 5 + name.utf8ByteSize ≤ s.len) (signed : s.len < 2^31)
    (h : At s base (words [(nameBytes name).len] ++ (nameBytes name ++ KBytes.zeros 1))) :
    stringAt s base = .ok name := by
  have len : (nameBytes name).len = name.utf8ByteSize := by
    simp [nameBytes, Writer.emitWords_length, ← ByteArray.size_data, ← String.size_toByteArray]
  have count : uint s base 4 = .ok (nameBytes name).len := h.left.word 0 (by simp) (by simp; omega)
  have endByte : uint s (base + 4 + (nameBytes name).len) 1 = .ok 0 :=
    h.right.right.get 0 1 0 (by decide +kernel)
  have part : At s (base + 4) (nameBytes name) := h.right.left
  have bytes : (s.slice (base + 4) (nameBytes name).len).toByteArray = name.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change (s.slice (base + 4) (nameBytes name).len).toList = name.toByteArray.data.toList
    rw [bytes_at part wf (Writer.emitWords_wf _ _) (by omega), nameBytes, Writer.emitBytes_bytes]
  simp [stringAt, stringSpan, count, endByte, aligned, show base + 4 + (nameBytes name).len < s.len by omega,
    bytes, String.fromUTF8?, name.isValidUTF8, check, bind, Except.bind, pure, Except.pure]

private def fieldHead (nullable : Bool) : KBytes :=
  words [halfwords 12 16, halfwords 4 8, halfwords 9 12, 12, 32, (if nullable then 1 else 0) + 512, 12]

private def intHead : KBytes := words [halfwords 8 12, halfwords 4 8, 8, 32, 1]

private def fieldTable (p : Nat) : Table := ⟨p + 12, p + 28, p, 4⟩
private def intTable (p : Nat) : Table := ⟨p + 36, p + 48, p + 28, 2⟩

private theorem field_tables {n : Bool} (f : At s base (fieldHead n)) (i : At s (base + 28) intHead)
    (origin : 4 ≤ base) (aligned : base % 4 = 0) (fits : base + 48 ≤ s.len) :
    table s (base + 12) = .ok (fieldTable base) ∧ table s (base + 36) = .ok (intTable base) := by
  have fd := f.get 12 4 12 (by cases n <;> decide +kernel)
  have fv := f.get 0 2 12 (by cases n <;> decide +kernel)
  have fs := f.get 2 2 16 (by cases n <;> decide +kernel)
  have id := i.get 8 4 8 (by decide +kernel)
  have iv := i.get 0 2 8 (by decide +kernel)
  have isz := i.get 2 2 12 (by decide +kernel)
  simp only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] at fv id iv isz
  simp (disch := omega) [table, ite_eq_left, fd, fv, fs, id, iv, isz, check, bind, Except.bind, pure, Except.pure,
    fieldTable, intTable, Nat.add_assoc, show base + 36 - 8 = base + 28 by omega]

private theorem field_read (name : String) (n : Bool) (wf : s.wf = true) (signed : s.len < 2^31)
    (origin : 4 ≤ base) (aligned : base % 4 = 0)
    (fits : base + (fieldBytes ⟨name, n, .int32⟩).len ≤ s.len)
    (h : At s base (fieldBytes ⟨name, n, .int32⟩)) :
    fieldWith s (base + 12) (readSchemaFieldType s) SchemaReader.Field.mk =
      .ok ⟨name, n, .primitive .int32⟩ := by
  rw [field_size] at fits
  dsimp only at fits
  simp only [fieldBytes, fieldFragment, Nat.reduceMul] at h
  change At s base (pad (fieldHead n ++ (intHead ++ (words [(nameBytes name).len] ++
    (nameBytes name ++ KBytes.zeros 1))))) at h
  have f : At s base (fieldHead n) := h.left.left
  have fldLen : (fieldHead n).len = 28 := by simp [fieldHead, words, Writer.emitWords_length]
  have i : At s (base + 28) intHead := by rw [← fldLen]; exact h.left.right.left
  have rawName : At s (base + 48) (words [(nameBytes name).len] ++ (nameBytes name ++ KBytes.zeros 1)) := by
    simpa only [fldLen, show intHead.len = 20 by decide +kernel, Nat.add_assoc, Nat.reduceAdd] using h.left.right.right
  obtain ⟨ft, it⟩ := field_tables f i origin aligned (by omega)
  have text := read_name name wf (by omega) (by omega) signed rawName
  have s0 := f.get 4 2 4 (by cases n <;> decide +kernel)
  have s1 := f.get 6 2 8 (by cases n <;> decide +kernel)
  have s2 := f.get 8 2 9 (by cases n <;> decide +kernel)
  have s3 := f.get 10 2 12 (by cases n <;> decide +kernel)
  have nm := f.get 16 4 32 (by cases n <;> decide +kernel)
  have null := f.get 20 1 (if n then 1 else 0) (by cases n <;> decide +kernel)
  have tag := f.get 21 1 2 (by cases n <;> decide +kernel)
  have ref := f.get 24 4 12 (by cases n <;> decide +kernel)
  have t0 := i.get 4 2 4 (by decide +kernel)
  have t1 := i.get 6 2 8 (by decide +kernel)
  have width := i.get 12 4 32 (by decide +kernel)
  have sign := i.get 16 1 1 (by decide +kernel)
  simp only [Nat.add_assoc, Nat.reduceAdd] at t0 t1 width sign
  cases n <;>
    simp (disch := omega) [fieldWith, ft, it, tableShape, fieldTable, intTable, string, optionalString, text,
      reference, target, require, Silmaril.Formats.Arrow.bool, scalar, slot, noTable, emptyVector, vector, readSchemaFieldType,
      primitiveFieldType, checkSignedInteger, check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
      s0, s1, s2, s3, nm, null, tag, ref, t0, t1, width, sign, Nat.add_assoc, ite_eq_left]

private def normalized (f : Field) : SchemaReader.Field := ⟨f.name, f.nullable, .primitive .int32⟩

private def objects (fs : List Field) := (fs.map fieldBytes).foldr (· ++ ·) KBytes.empty

/-- Advance the vector of relative offsets and the padded objects together.
Both cursors are measured from the Schema payload at Message byte 48. -/
private theorem field_at (fs : List Field) (kinds : ∀ f ∈ fs, f.type = .int32)
    (wf : s.wf = true) (signed : s.len < 2^31) (pos start : Nat)
    (before : pos + 4 * fs.length ≤ start) (aligned : start % 4 = 0)
    (within : 48 + start + (objects fs).len ≤ s.len)
    (refs : At s (48 + pos) (words (fieldOffsets pos start (fs.map fieldBytes))))
    (fields : At s (48 + start) (objects fs))
    (k : Nat) (lt : k < fs.length) :
    (do
      let atField ← target s (48 + pos + 4 * k)
      fieldWith s atField (readSchemaFieldType s) SchemaReader.Field.mk) = .ok (normalized fs[k]) := by
  induction fs generalizing pos start k with
  | nil => simp at lt
  | cons f fs ih =>
    change At s (48 + start) (fieldBytes f ++ objects fs) at fields
    change 48 + start + ((fieldBytes f).len + (objects fs).len) ≤ s.len at within
    have parts := split_words (xs := [start + 12 - pos])
      (ys := fieldOffsets (pos + 4) (start + (fieldBytes f).len) (fs.map fieldBytes)) refs
    have size := field_size f
    simp only [List.length_cons] at before
    cases k with
    | zero =>
      have word : uint s (48 + pos) 4 = .ok (start + 12 - pos) :=
        parts.left.word 0 (by simp) (by simp; omega)
      have pick : target s (48 + pos) = .ok (48 + start + 12) := by
        simp [target, word, check, show 4 ≤ start + 12 - pos by omega,
          show start + 12 - pos < 2^31 by omega, bind, Except.bind, pure, Except.pure]
        omega
      obtain ⟨name, nullable, ty⟩ := f
      have type : ty = .int32 := kinds ⟨name, nullable, ty⟩ (by simp)
      subst ty
      simp only [Nat.mul_zero, Nat.add_zero, pick, bind, Except.bind, List.getElem_cons_zero]
      exact field_read name nullable wf signed (by omega) (by omega) (by omega) fields.left
    | succ k =>
      have pad := Writer.padding_aligned (53 + f.name.utf8ByteSize)
      have next := ih (fun _ mem => kinds _ (.tail _ mem)) (pos + 4) (start + (fieldBytes f).len)
        (by omega) (by omega) (by omega)
        (by simpa [words, Writer.emitWords_length, Nat.add_assoc] using parts.right)
        (by simpa only [Nat.add_assoc] using fields.right) k (by simpa using lt)
      rw [show 48 + pos + 4 * (k + 1) = 48 + (pos + 4) + 4 * k by omega]
      exact next

private def schemaHead := [halfwords 8 8, halfwords 0 4, 8, 4]
private def schemaTable : Table := ⟨56, 64, 48, 2⟩

private theorem message (limits : Limits) (wf : s.wf = true) (cap : s.len ≤ limits.metadataBytes)
    (fits : 68 ≤ s.len) (h : At s 0 (messagePrefix 1 56 0)) (v : At s 48 (words schemaHead)) :
    messageParts limits s = .ok (1, schemaTable, 0) := by
  have start := h.get 0 4 24 (by decide +kernel)
  have md := h.get 24 4 20 (by decide +kernel)
  have mv := h.get 4 2 12 (by decide +kernel)
  have ms := h.get 6 2 24 (by decide +kernel)
  have s0 := h.get 8 2 4 (by decide +kernel)
  have s1 := h.get 10 2 6 (by decide +kernel)
  have s2 := h.get 12 2 8 (by decide +kernel)
  have s3 := h.get 14 2 16 (by decide +kernel)
  have version := h.get 28 2 4 (by decide +kernel)
  have tag := h.get 30 1 1 (by decide +kernel)
  have payload := h.get 32 4 24 (by decide +kernel)
  have body := h.get 40 8 0 (by decide +kernel)
  have sd := v.get 8 4 8 (by decide +kernel)
  have sv := v.get 0 2 8 (by decide +kernel)
  have ss := v.get 2 2 8 (by decide +kernel)
  simp only [Nat.reduceAdd] at start md mv ms s0 s1 s2 s3 version tag payload body sd sv ss
  simp (disch := omega) [messageParts, wf, Nat.not_lt.mpr cap, table, target, check, ite_eq_left, schemaTable,
    start, md, mv, ms, s0, s1, s2, s3, version, tag, payload, body, sd, sv, ss,
    tableShape, scalar, slot, reference, emptyVector, vector, require,
    bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem vector_start (limits : Limits) (n : Nat) (fits : 68 + n * 4 ≤ s.len)
    (cap : n ≤ limits.fields) (head : At s 48 (words schemaHead)) (count : uint s 64 4 = .ok n) :
    schemaFields limits s schemaTable readSchemaEndianness
      (fun () => emptyVector s schemaTable 3 8 8 .schemaFeatures) = .ok (.little, 68, n) := by
  have endian : uint s 52 2 = .ok 0 := head.get 4 2 0 (by decide +kernel)
  have fields : uint s 54 2 = .ok 4 := head.get 6 2 4 (by decide +kernel)
  have ref : uint s 60 4 = .ok 4 := head.get 12 4 4 (by decide +kernel)
  simp [schemaFields, schemaTable, tableShape, scalar, slot, vector, reference, target, emptyVector,
    readSchemaEndianness, endian, fields, ref, count, fits, Nat.not_lt.mpr cap,
    check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem read_schema (limits : Limits) (fs : List Field) (kinds : ∀ f ∈ fs, f.type = .int32)
    (wf : s.wf = true) (cap : s.len ≤ limits.metadataBytes) (signed : s.len < 2^31)
    (width : fs.length ≤ limits.fields) (len : s.len = 48 + schemaPayloadSize fs)
    (h : At s 0 (schemaBytes fs 0)) : SchemaReader.readMessage limits s = .ok ⟨.little, fs.map normalized⟩ := by
  let last := 20 + fs.length * 4
  let gap := Writer.padding last
  let offsets := fieldOffsets 20 (last + gap) (fs.map fieldBytes)
  have n : offsets.length = fs.length := by simp [offsets, vectorLength]
  have extent : s.len = 48 + (last + gap) + (objects fs).len := by
    simp only [len, schemaPayloadSize, objects, objects_size, last, gap, Nat.add_assoc]
  have msgHead : At s 0 (messagePrefix 1 56 0) := h.left
  have payload : At s 48 (schemaPayload fs) := h.right
  simp only [schemaPayload, schemaPayloadOf, List.length_map] at payload
  change At s 48 (words (schemaHead ++ (fs.length :: offsets)) ++
    (KBytes.zeros gap ++ objects fs)) at payload
  have vec := split_words payload.left
  have counts : At s 64 (words (fs.length :: offsets)) := vec.right
  have count : uint s 64 4 = .ok fs.length := counts.word 0 (by simp) (by simp; unfold last at extent; omega)
  have refs : At s 68 (words offsets) := (split_words (xs := [fs.length]) counts).right
  have entries : At s (48 + (last + gap)) (objects fs) := by
    have size : (words (schemaHead ++ (fs.length :: offsets))).len = last := by
      simp [words, Writer.emitWords_length, schemaHead, last, n]; omega
    simpa only [size, zeros_length, Nat.add_assoc] using payload.right.right
  have fits : 68 + fs.length * 4 ≤ s.len := by unfold last at extent; omega
  have msg := message limits wf cap (by omega) msgHead vec.left
  have start := vector_start limits fs.length fits width vec.left count
  let get := fun k => do
    let pos ← target s (68 + 4 * k)
    fieldWith s pos (readSchemaFieldType s) SchemaReader.Field.mk
  have reads : (List.range fs.length).mapM get = .ok (fs.map normalized) := by
    rw [← List.length_map (f := normalized) (as := fs)]
    apply read_range
    intro k lt
    rw [List.getElem_map]
    exact field_at fs kinds wf signed 20 (last + gap) (by unfold last; omega)
      (by have := Writer.padding_aligned last; unfold gap; omega) (by omega) refs entries k (by simpa using lt)
  unfold SchemaReader.readMessage
  rw [msg]
  simp only [normalizedSchema, schemaWith, start, bind, Except.bind, pure, Except.pure]
  erw [reads]
  rfl

theorem readSchema_int32 {limits : Limits} (fs : List Field) (kinds : ∀ f ∈ fs, f.type = .int32)
    (width : fs.length ≤ limits.fields) (signed : 48 + schemaPayloadSize fs < 2^31)
    (cap : 48 + schemaPayloadSize fs ≤ limits.metadataBytes) :
    let bytes := schemaBytes fs 0
    SchemaReader.readMessage limits (bytes.slice 0 bytes.len) =
      .ok ⟨.little, fs.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩ := by
  have wf := schema_wf fs 0
  have len : ((schemaBytes fs 0).slice 0 (schemaBytes fs 0).len).len = 48 + schemaPayloadSize fs :=
    (KBytes.len_slice _ _ _).trans (schema_size fs 0)
  exact read_schema limits fs kinds (KBytes.wf_slice _ _ _ wf (by simp)) (by rwa [len])
    (by rwa [len]) width len (At.slice wf)

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema
