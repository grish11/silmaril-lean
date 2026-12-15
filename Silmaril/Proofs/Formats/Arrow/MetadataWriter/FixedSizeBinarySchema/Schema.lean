module

public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Defs
import all Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Size
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter.Wire
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
open Int32Schema (split_words nameBytes read_name schemaHead message vector_start fieldTable)
open Record (At read_range)

variable {s : KBytes} {base : Nat}

private theorem fragment_size (f : Declaration) :
    (fragment f).len = (53 + f.name.utf8ByteSize) + Writer.padding (53 + f.name.utf8ByteSize) := by
  have size : f.name.toByteArray.data.toList.length = f.name.utf8ByteSize := rfl
  simp only [fragment, fieldFragment, pad, words, Writer.emitWords_length, append_length, zeros_length,
    List.length_cons, List.length_nil, List.length_map, size]
  rw [show 4 * 7 + (4 * 5 + (4 * 1 + (1 * f.name.utf8ByteSize + 1))) = 53 + f.name.utf8ByteSize by omega]

private def objects (fs : List Declaration) := (fs.map fragment).foldr (· ++ ·) KBytes.empty

private theorem objects_size (fs : List Declaration) :
    (objects fs).len = (fs.map fun f => let n := 53 + f.name.utf8ByteSize; n + Writer.padding n).sum ∧
      (objects fs).len % 8 = 0 ∧ (objects fs).wf = true := by
  induction fs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons f fs ih =>
    have wf : (fragment f).wf = true := by
      apply pad_wf
      repeat first | exact Writer.emitWords_wf _ _ | apply KBytes.wf_append | rfl
    refine ⟨?_, ?_, KBytes.wf_append wf ih.2.2⟩
    · simp only [objects, List.map_cons, List.foldr_cons, List.sum_cons, append_length, fragment_size]
      exact congrArg _ ih.1
    · change ((fragment f).len + (objects fs).len) % 8 = 0
      rw [Nat.add_mod, fragment_size, Writer.padding_aligned, ih.2.1]

public theorem metadata_extent (fs : List Declaration) :
    (metadata fs).wf = true ∧ (metadata fs).len = schemaSize fs ∧
      0 < schemaSize fs ∧ schemaSize fs % 8 = 0 := by
  obtain ⟨size, align, wf⟩ := objects_size fs
  refine ⟨KBytes.wf_append (KBytes.wf_append (Writer.emitWords_wf _ _) (Writer.emitWords_wf _ _))
    (KBytes.wf_append (Writer.emitWords_wf _ _) (KBytes.wf_append rfl wf)), ?_⟩
  have := Writer.padding_aligned (20 + fs.length * 4)
  simp only [metadata, schemaSize, messagePrefix, schemaPayloadOf, words, longs, Writer.emitWords_length,
    append_length, zeros_length, List.length_cons, List.length_nil, List.length_map, vectorLength, ← size]
  unfold objects at *
  omega

private def fieldHead (nullable : Bool) : KBytes :=
  words [halfwords 12 16, halfwords 4 8, halfwords 9 12, 12, 32, (if nullable then 1 else 0) + 3840, 12]

private def typeHead : KBytes := words [halfwords 6 8, 4, 8]
private def fixedHead (width : Nat) : KBytes := words [halfwords 6 8, 4, 8, width, 0]

private def fixedTable (p : Nat) : Table := ⟨p + 36, p + 44, p + 28, 1⟩

private theorem field_tables {n : Bool} (f : At s base (fieldHead n)) (i : At s (base + 28) typeHead)
    (origin : 4 ≤ base) (aligned : base % 4 = 0) (fits : base + 48 ≤ s.len) :
    table s (base + 12) = .ok (fieldTable base) ∧ table s (base + 36) = .ok (fixedTable base) := by
  have fd := f.get 12 4 12 (by cases n <;> decide +kernel)
  have fv := f.get 0 2 12 (by cases n <;> decide +kernel)
  have fs := f.get 2 2 16 (by cases n <;> decide +kernel)
  have id := i.get 8 4 8 (by decide +kernel)
  have iv := i.get 0 2 6 (by decide +kernel)
  have isz := i.get 2 2 8 (by decide +kernel)
  simp only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] at fv id iv isz
  simp (disch := omega) [table, ite_eq_left, fd, fv, fs, id, iv, isz, check, bind, Except.bind, pure, Except.pure,
    fieldTable, fixedTable, Nat.add_assoc, show base + 36 - 8 = base + 28 by omega]

private theorem field_read (name : String) (n : Bool) (width : Nat) (valid : WidthOK width) (wf : s.wf = true) (signed : s.len < 2^31)
    (origin : 4 ≤ base) (aligned : base % 4 = 0)
    (fits : base + (fragment ⟨name, n, width⟩).len ≤ s.len)
    (h : At s base (fragment ⟨name, n, width⟩)) :
    fieldWith s (base + 12) (fixed s) Declaration.mk =
      .ok ⟨name, n, width⟩ := by
  rw [fragment_size] at fits
  dsimp only at fits
  simp only [fragment, fieldFragment, Nat.reduceMul] at h
  change At s base (pad (fieldHead n ++ (fixedHead width ++ (words [(nameBytes name).len] ++
    (nameBytes name ++ KBytes.zeros 1))))) at h
  have f : At s base (fieldHead n) := h.left.left
  have fldLen : (fieldHead n).len = 28 := by simp [fieldHead, words, Writer.emitWords_length]
  have obj : At s (base + 28) (fixedHead width) := by rw [← fldLen]; exact h.left.right.left
  have i : At s (base + 28) typeHead :=
    (split_words (xs := [halfwords 6 8, 4, 8]) (ys := [width, 0]) obj).left
  have rawName : At s (base + 48) (words [(nameBytes name).len] ++ (nameBytes name ++ KBytes.zeros 1)) := by
    simpa only [fldLen, show (fixedHead width).len = 20 by simp [fixedHead, words, Writer.emitWords_length], Nat.add_assoc, Nat.reduceAdd] using h.left.right.right
  obtain ⟨ft, it⟩ := field_tables f i origin aligned (by omega)
  have text := read_name name wf (by omega) (by omega) signed rawName
  have s0 := f.get 4 2 4 (by cases n <;> decide +kernel)
  have s1 := f.get 6 2 8 (by cases n <;> decide +kernel)
  have s2 := f.get 8 2 9 (by cases n <;> decide +kernel)
  have s3 := f.get 10 2 12 (by cases n <;> decide +kernel)
  have nm := f.get 16 4 32 (by cases n <;> decide +kernel)
  have null := f.get 20 1 (if n then 1 else 0) (by cases n <;> decide +kernel)
  have tag := f.get 21 1 15 (by cases n <;> decide +kernel)
  have ref := f.get 24 4 12 (by cases n <;> decide +kernel)
  have t0 := i.get 4 2 4 (by decide +kernel)
  have fitsWidth : width < 256 ^ 4 := Nat.lt_trans valid.2 (by decide)
  have byteWidth : uint s (base + 28 + 12) 4 = .ok width :=
    obj.word (w := 4) (xs := [halfwords 6 8, 4, 8, width, 0]) 3 (by simp) fitsWidth
  simp only [Nat.add_assoc, Nat.reduceAdd] at t0 byteWidth
  cases n <;>
    simp (disch := omega) [fieldWith, ft, it, tableShape, fieldTable, fixedTable, string, optionalString, text,
      reference, target, require, Silmaril.Formats.Arrow.bool, scalar, slot, noTable, emptyVector, vector, fixed,
      check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
      s0, s1, s2, s3, nm, null, tag, ref, t0, byteWidth, Nat.add_assoc, ite_eq_left]

/-- Advance the vector of relative offsets and the padded objects together.
Both cursors are measured from the Schema payload at Message byte 48. -/
private theorem field_at (fs : List Declaration) (valid : ∀ f ∈ fs, WidthOK f.width)
    (wf : s.wf = true) (signed : s.len < 2^31) (pos start : Nat)
    (before : pos + 4 * fs.length ≤ start) (aligned : start % 4 = 0)
    (within : 48 + start + (objects fs).len ≤ s.len)
    (refs : At s (48 + pos) (words (fieldOffsets pos start (fs.map fragment))))
    (fields : At s (48 + start) (objects fs))
    (k : Nat) (lt : k < fs.length) :
    (do
      let atField ← target s (48 + pos + 4 * k)
      fieldWith s atField (fixed s) Declaration.mk) = .ok (fs[k]) := by
  induction fs generalizing pos start k with
  | nil => simp at lt
  | cons f fs ih =>
    change At s (48 + start) (fragment f ++ objects fs) at fields
    change 48 + start + ((fragment f).len + (objects fs).len) ≤ s.len at within
    have parts := split_words (xs := [start + 12 - pos])
      (ys := fieldOffsets (pos + 4) (start + (fragment f).len) (fs.map fragment)) refs
    have size := fragment_size f
    simp only [List.length_cons] at before
    cases k with
    | zero =>
      have word : uint s (48 + pos) 4 = .ok (start + 12 - pos) :=
        parts.left.word 0 (by simp) (by simp; omega)
      have pick : target s (48 + pos) = .ok (48 + start + 12) := by
        simp [target, word, check, show 4 ≤ start + 12 - pos by omega,
          show start + 12 - pos < 2^31 by omega, bind, Except.bind, pure, Except.pure]
        omega
      have h := valid f (by simp)
      obtain ⟨name, nullable, width⟩ := f
      simp only [Nat.mul_zero, Nat.add_zero, pick, bind, Except.bind, List.getElem_cons_zero]
      exact field_read name nullable width h wf signed (by omega) (by omega) (by omega) fields.left
    | succ k =>
      have pad := Writer.padding_aligned (53 + f.name.utf8ByteSize)
      have next := ih (fun f hf => valid f (.tail _ hf)) (pos + 4) (start + (fragment f).len)
        (by omega) (by omega) (by omega)
        (by simpa [words, Writer.emitWords_length, Nat.add_assoc] using parts.right)
        (by simpa only [Nat.add_assoc] using fields.right) k (by simpa using lt)
      rw [show 48 + pos + 4 * (k + 1) = 48 + (pos + 4) + 4 * k by omega]
      exact next

private theorem read_schema (limits : Limits) (fs : List Declaration) (valid : ∀ f ∈ fs, WidthOK f.width)
    (wf : s.wf = true) (cap : s.len ≤ limits.metadataBytes) (signed : s.len < 2^31)
    (width : fs.length ≤ limits.fields) (len : s.len = schemaSize fs)
    (h : At s 0 (metadata fs)) : readMetadata limits s = .ok fs := by
  let last := 20 + fs.length * 4
  let gap := Writer.padding last
  let offsets := fieldOffsets 20 (last + gap) (fs.map fragment)
  have n : offsets.length = fs.length := by simp [offsets, vectorLength]
  have extent : s.len = 48 + (last + gap) + (objects fs).len := by
    rw [(objects_size fs).1, len]
    rfl
  have msgHead : At s 0 (messagePrefix 1 56 0) := h.left
  have payload : At s 48 (schemaPayloadOf (fs.map fragment)) := h.right
  simp only [schemaPayloadOf, List.length_map] at payload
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
    fieldWith s pos (fixed s) Declaration.mk
  have reads : (List.range fs.length).mapM get = .ok fs := by
    apply read_range
    intro k lt
    exact field_at fs valid wf signed 20 (last + gap) (by unfold last; omega)
      (by have := Writer.padding_aligned last; unfold gap; omega) (by omega) refs entries k (by simpa using lt)
  unfold readMetadata readMixedSchema
  rw [msg]
  simp only [schemaWith, start, bind, Except.bind, pure, Except.pure]
  erw [reads]
  rfl

public theorem read_metadata {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    readMetadata l ((metadata fs).slice 0 (schemaSize fs)) = .ok fs := by
  obtain ⟨wf, size, _⟩ := metadata_extent fs
  rw [← size]
  have len := (KBytes.len_slice (metadata fs) 0 (metadata fs).len).trans size
  exact read_schema l fs h.widths (KBytes.wf_slice _ _ _ wf (by simp)) (len ▸ h.budget)
    (len ▸ h.signed) h.fields len (At.slice wf)

public theorem header_wf (fs : List Declaration) : (header fs).wf = true :=
  KBytes.wf_append (KBytes.wf_append rfl rfl) (metadata_extent fs).1

public theorem read_schema_at {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    readSchema l input = .ok (fs, 8 + schemaSize fs) := by
  obtain ⟨_, size, pos, align⟩ := metadata_extent fs
  have env := StreamWriter.readEnvelope_of_metadata pos h.signed align h.budget (Nat.le_of_eq size.symm)
  have start := w.readEnvelope_at rfl (header_wf fs) env
  have slice := w.slice 8 (schemaSize fs) (by change 8 + _ ≤ 8 + _; omega)
  simp only [Nat.zero_add, header, StreamWriter.metadataPrefixWindow pos] at slice
  simp [readSchema, valid, start, slice, read_metadata h, bind, Except.bind, pure, Except.pure]

public theorem emit_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs) :
    emitSchema l fs = .ok (header fs) := by
  have read := read_schema_at h (header_wf fs) .self
  simp [emitSchema, Nat.not_lt.mpr h.fields, Nat.not_le.mpr h.signed, Nat.not_lt.mpr h.budget,
    read, bind, Except.bind, pure, Except.pure]
  exact h.widths

public theorem bind_schema {l : Limits} {fs : List Declaration} (h : SchemaBounds l fs)
    {input : KBytes} (valid : input.wf = true) (w : StreamWriter.Window (header fs) input 0) :
    ∃ b, bindSchema l input = .ok b ∧ b.fields = fs ∧ b.next = 8 + schemaSize fs := by
  have read := read_schema_at h valid w
  unfold bindSchema
  split
  · rename_i e eq
    rw [read] at eq
    cases eq
  · rename_i fields next eq
    cases Except.ok.inj (eq.symm.trans read)
    exact ⟨_, rfl, rfl, rfl⟩

public theorem emit_schema_iff {l : Limits} {fs : List Declaration} {bytes : KBytes} :
    emitSchema l fs = .ok bytes ↔ SchemaBounds l fs ∧ bytes = header fs := by
  constructor
  · intro emitted
    have count : ¬ fs.length > l.fields := by
      intro over
      simp [emitSchema, over, bind, Except.bind] at emitted
    have signed : ¬ schemaSize fs ≥ 2^31 := by
      intro over
      simp only [emitSchema, count, over, ↓reduceIte] at emitted
      cases emitted
    have cap : ¬ schemaSize fs > l.metadataBytes := by
      intro over
      simp only [emitSchema, count, signed, over, ↓reduceIte] at emitted
      cases emitted
    have widths : ∀ f ∈ fs, WidthOK f.width := by
      apply Classical.byContradiction
      intro bad
      simp only [emitSchema, count, signed, cap, ite_eq_left bad, ↓reduceIte] at emitted
      cases emitted
    have h : SchemaBounds l fs := ⟨widths, by omega, by omega, by omega⟩
    exact ⟨h, Except.ok.inj (emitted.symm.trans (emit_schema h))⟩
  · rintro ⟨bounds, rfl⟩
    exact emit_schema bounds

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
