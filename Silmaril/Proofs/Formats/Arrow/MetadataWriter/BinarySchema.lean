module

public import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Size
import all Silmaril.Proofs.Formats.Arrow.MetadataWriter.Int32Schema

/-! Named flat fields of the recursive V5 writer. The Field vtable follows
the object, the type table is at byte 56 and the empty child vector at 68. -/

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.BinarySchema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter.Wire
open RecursiveSchema.Binary (Kind)
open RecursiveSchema.Writer.Wire (fieldHeaderWith fieldPrefixWith fieldFragmentWith nameFragment
  typeFragmentWith metadataWith metadataSize fieldSize fieldPrefixSize schemaPrefixSize)
open Record (At)
open Int32Schema (split_words nameBytes read_name schemaHead schemaTable)

variable {s : KBytes} {p : Nat}

private abbrev F := RecursiveSchema.Field Kind
private inductive Scalar where
  | int32 | int64 | binary

private def kind : Scalar → Kind
  | .int32 => .wire .int32
  | .int64 => .wire .int64
  | .binary => .binary

private def bitWidth : Scalar → Nat
  | .int32 => 32
  | .int64 => 64
  | .binary => 0

private def flat (f : F) : Prop := ∃ (name : String) (n : Bool) (b : Scalar), f = .node name n (kind b) []
private def fragment (f : F) := fieldFragmentWith id f
private def head (n : Bool) (b : Scalar) := fieldHeaderWith (some "") n (kind b) 0

private theorem parts (name : String) (n : Bool) (b : Scalar) :
    fragment (.node name n (kind b) []) =
      pad (head n b ++ (words [0] ++ nameFragment name)) ++ KBytes.empty := by
  simp [fragment, fieldFragmentWith, fieldPrefixWith, head, fieldHeaderWith, fieldOffsets]

private theorem head_len (n : Bool) (b : Scalar) : (head n b).len = 68 := by
  cases b <;> simp [head, kind, fieldHeaderWith, typeFragmentWith, words, append_length, Writer.emitWords_length]

private theorem extent {f : F} (h : flat f) :
    (fragment f).wf = true ∧ (fragment f).len = fieldSize f ∧
      77 ≤ (fragment f).len ∧ (fragment f).len % 8 = 0 := by
  obtain ⟨name, n, b, rfl⟩ := h
  rw [parts]
  constructor
  · apply KBytes.wf_append _ rfl
    apply pad_wf
    cases b <;> simp only [head, fieldHeaderWith, nameFragment, words] <;>
      repeat first | exact Writer.emitWords_wf _ _ | apply KBytes.wf_append | rfl
  · have size : name.toByteArray.data.toList.length = name.utf8ByteSize := rfl
    have a := Writer.padding_aligned (77 + name.utf8ByteSize)
    simp [pad, nameFragment, words, append_length, zeros_length, head_len, Writer.emitWords_length,
      fieldSize, fieldPrefixSize, RecursiveSchema.Writer.Wire.vectorEnd, RecursiveSchema.Writer.Wire.nameSize,
      size, show KBytes.empty.len = 0 from rfl, ← Nat.add_assoc]
    rw [show 76 + name.utf8ByteSize + 1 = 77 + name.utf8ByteSize by omega]
    omega

private def ft (p : Nat) : Table := ⟨p + 12, p + 32, p + 32, 6⟩
private def ty (p : Nat) (b : Scalar) : Table :=
  ⟨p + 56, p + (if bitWidth b = 0 then 60 else 68), p + 48, if bitWidth b = 0 then 0 else 2⟩

private theorem tables {n : Bool} {b : Scalar} (h : At s p (head n b))
    (aligned : p % 4 = 0) (fits : p + 72 ≤ s.len) :
    table s (p + 12) = .ok (ft p) ∧ table s (p + 56) = .ok (ty p b) := by
  have fd := h.get 12 4 (2^32 - 20) (by cases n <;> cases b <;> decide +kernel)
  have fv := h.get 32 2 16 (by cases n <;> cases b <;> decide +kernel)
  have fs := h.get 34 2 20 (by cases n <;> cases b <;> decide +kernel)
  have td := h.get 56 4 8 (by cases n <;> cases b <;> decide +kernel)
  have tv := h.get 48 2 (if bitWidth b = 0 then 4 else 8) (by cases n <;> cases b <;> decide +kernel)
  have ts := h.get 50 2 (if bitWidth b = 0 then 4 else 12) (by cases n <;> cases b <;> decide +kernel)
  cases b <;> simp (disch := omega) [bitWidth, table, ite_eq_left, fd, fv, fs, td, tv, ts, check,
    bind, Except.bind, pure, Except.pure, ft, ty, Nat.add_assoc, show p + 56 - 8 = p + 48 by omega]

private theorem header (name : String) (n : Bool) (b : Scalar) (wf : s.wf = true) (signed : s.len < 2^31)
    (aligned : p % 4 = 0) (fits : p + (fragment (.node name n (kind b) [])).len ≤ s.len)
    (atField : At s p (fragment (.node name n (kind b) []))) :
    RecursiveSchema.Binary.header s (p + 12) = .ok ⟨name, n, kind b, p + 72, 0⟩ := by
  have len := (extent ⟨name, n, b, rfl⟩).2.1
  simp only [fieldSize, List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero, fieldPrefixSize,
    RecursiveSchema.Writer.Wire.vectorEnd, RecursiveSchema.Writer.Wire.nameSize] at len
  rw [parts] at atField
  have h : At s p (head n b) := atField.left.left.left
  have tail : At s (p + 68) (words [0] ++ nameFragment name) := by
    rw [← head_len n b]; exact atField.left.left.right
  have nm : At s (p + 72) (nameFragment name) := tail.right
  have size : (nameBytes name).len = name.utf8ByteSize := by
    simp [nameBytes, Writer.emitWords_length, ← ByteArray.size_data, ← String.size_toByteArray]
  have text := read_name (base := p + 72) name wf (by omega) (by omega) signed (by rw [size]; exact nm)
  obtain ⟨field, payload⟩ := tables h aligned (by omega)
  have count : uint s (p + 68) 4 = .ok 0 := tail.left.word 0 (by simp) (by simp)
  have s0 := h.get 36 2 4 (by cases n <;> cases b <;> decide +kernel)
  have s1 := h.get 38 2 8 (by cases n <;> cases b <;> decide +kernel)
  have s2 := h.get 40 2 9 (by cases n <;> cases b <;> decide +kernel)
  have s3 := h.get 42 2 12 (by cases n <;> cases b <;> decide +kernel)
  have s4 := h.get 44 2 0 (by cases n <;> cases b <;> decide +kernel)
  have s5 := h.get 46 2 16 (by cases n <;> cases b <;> decide +kernel)
  have ref := h.get 16 4 56 (by cases n <;> cases b <;> decide +kernel)
  have null := h.get 20 1 (if n then 1 else 0) (by cases n <;> cases b <;> decide +kernel)
  have tag := h.get 21 1 (if bitWidth b = 0 then 4 else 2) (by cases n <;> cases b <;> decide +kernel)
  have typ := h.get 24 4 32 (by cases n <;> cases b <;> decide +kernel)
  have child := h.get 28 4 40 (by cases n <;> cases b <;> decide +kernel)
  have t0 := h.get 52 2 (if bitWidth b = 0 then 0 else 4) (by cases n <;> cases b <;> decide +kernel)
  have t1 := h.get 54 2 (if bitWidth b = 0 then 0 else 8) (by cases n <;> cases b <;> decide +kernel)
  have width := h.get 60 4 (bitWidth b) (by cases n <;> cases b <;> decide +kernel)
  have sign := h.get 64 1 (if bitWidth b = 0 then 0 else 1) (by cases n <;> cases b <;> decide +kernel)
  have started : RecursiveSchema.Wire.fieldPrefix s (p + 12) =
      .ok (ft p, some name, n, if bitWidth b = 0 then 4 else 2) := by
    cases n <;> cases b <;>
      simp (disch := omega) [bitWidth, RecursiveSchema.Wire.fieldPrefix, field, ft, tableShape, optionalString,
        text, reference, target, Silmaril.Formats.Arrow.bool, scalar, slot, check, bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, s0, s1, s2, ref, null, tag, Nat.add_assoc, ite_eq_left]
  unfold RecursiveSchema.Binary.header RecursiveSchema.Wire.taggedFieldHeader
  split
  · rename_i e bad
    rw [started] at bad; contradiction
  · rename_i t a v d read
    cases Except.ok.inj (started.symm.trans read)
    cases b <;>
      simp (disch := omega) [bitWidth, ft, ty, kind, RecursiveSchema.Wire.readKind, Binary.typeTag, payload, tableShape,
        reference, target, require, scalar, slot, noTable, emptyVector, vector, checkSignedInteger,
        Silmaril.Formats.Arrow.bool, check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        s3, s4, s5, typ, child, count, t0, t1, width, sign, Nat.add_assoc, ite_eq_left]

private def objects (fs : List F) := (fs.map fragment).foldr (· ++ ·) KBytes.empty

private theorem objects_extent (fs : List F) (shapes : ∀ f ∈ fs, flat f) :
    (objects fs).wf = true ∧ (objects fs).len = (fs.map fieldSize).sum ∧ (objects fs).len % 8 = 0 := by
  induction fs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons f fs ih =>
    rw [List.forall_mem_cons] at shapes
    obtain ⟨ok, size, _, aligned⟩ := extent shapes.1
    obtain ⟨ok', size', aligned'⟩ := ih shapes.2
    rw [show objects (f :: fs) = fragment f ++ objects fs from rfl, append_length]
    exact ⟨KBytes.wf_append ok ok', by simp [size, size'], by omega⟩

/-- One forward displacement per field. Each childless field spends one
unit of the global field budget, even if its name occurs more than once. -/
private theorem fields (fs : List F) (shapes : ∀ f ∈ fs, flat f)
    (wf : s.wf = true) (signed : s.len < 2^31) (pos start depth fuel : Nat)
    (before : pos + 4 * fs.length ≤ start) (aligned : start % 4 = 0)
    (within : 48 + start + (objects fs).len ≤ s.len)
    (refs : At s (48 + pos) (words (fieldOffsets pos start (fs.map fragment))))
    (entries : At s (48 + start) (objects fs)) (room : fs.length ≤ fuel) (deep : fs ≠ [] → 0 < depth) :
    RecursiveSchema.readFieldsAt s (RecursiveSchema.readFieldAtFor s depth)
      fs.length (48 + pos) fuel = .ok (fs, fuel - fs.length) := by
  induction fs generalizing pos start fuel with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forall_mem_cons] at shapes
    have d := deep (by simp)
    simp only [List.length_cons] at before room
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    change At s (48 + start) (fragment f ++ objects fs) at entries
    change 48 + start + ((fragment f).len + (objects fs).len) ≤ s.len at within
    obtain ⟨_, _, size, pad⟩ := extent shapes.1
    have refs := split_words (xs := [start + 12 - pos])
      (ys := fieldOffsets (pos + 4) (start + (fragment f).len) (fs.map fragment)) refs
    have word : uint s (48 + pos) 4 = .ok (start + 12 - pos) :=
      refs.left.word 0 (by simp) (by simp; omega)
    have pick : RecursiveSchema.Wire.fieldOffset s (48 + pos) = .ok (48 + start + 12) := by
      simp [RecursiveSchema.Wire.fieldOffset, target, word, check, show 4 ≤ start + 12 - pos by omega,
        show start + 12 - pos < 2^31 by omega, bind, Except.bind, pure, Except.pure]
      omega
    have next := ih shapes.2 (pos + 4) (start + (fragment f).len) fuel (by omega) (by omega) (by omega)
      (by simpa [words, Writer.emitWords_length, Nat.add_assoc] using refs.right)
      (by simpa only [Nat.add_assoc] using entries.right) (by omega) (fun _ => d)
    have one : RecursiveSchema.readFieldAtFor s depth (48 + start + 12) (fuel + 1) = .ok (f, fuel) := by
      obtain ⟨name, n, b, rfl⟩ := shapes.1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
      have read := header name n b wf signed (by omega) (by omega) entries.left
      change RecursiveSchema.SchemaKind.header (K := Kind) _ _ = _ at read
      simp only [RecursiveSchema.readFieldAtFor, read, Except.mapError, bind, Except.bind]
      cases b <;> rfl
    rw [← Nat.add_assoc] at next
    simp only [List.length_cons, RecursiveSchema.readFieldsAt, pick, one, next, Except.mapError, bind, Except.bind,
      pure, Except.pure, Nat.succ_sub_succ_eq_sub]

private theorem root (limits : Limits) (n : Nat) (wf : s.wf = true) (cap : s.len ≤ limits.metadataBytes)
    (fits : 68 + n * 4 ≤ s.len) (msg : At s 0 (messagePrefix 1 56 0))
    (v : At s 48 (words schemaHead)) (count : uint s 64 4 = .ok n) :
    RecursiveSchema.Wire.rootFields limits s = .ok (68, n) := by
  have start := Int32Schema.message limits wf cap (by omega) msg v
  have endian : uint s 52 2 = .ok 0 := v.get 4 2 0 (by decide +kernel)
  have fields : uint s 54 2 = .ok 4 := v.get 6 2 4 (by decide +kernel)
  have ref : uint s 60 4 = .ok 4 := v.get 12 4 4 (by decide +kernel)
  simp [RecursiveSchema.Wire.rootFields, start, schemaTable, tableShape, scalar, slot, vector, reference, target,
    emptyVector, endian, fields, ref, count, fits, check, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem readSchema_flat (limits : RecursiveSchema.Limits) (schema : RecursiveSchema.Binary.Schema)
    (flatFields : ∀ f ∈ schema.fields, flat f)
    (width : schema.fields.length ≤ limits.ipc.fields) (deep : schema.fields ≠ [] → 0 < limits.depth)
    (signed : metadataSize schema < 2^31) (cap : metadataSize schema ≤ limits.ipc.metadataBytes) :
    let bytes := metadataWith id schema
    bytes.wf = true ∧ bytes.len = metadataSize schema ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧
      RecursiveSchema.readMessageFor Kind limits (bytes.slice 0 bytes.len) = .ok schema := by
  obtain ⟨fs⟩ := schema
  let bytes := metadataWith id ⟨fs⟩
  let last := 20 + fs.length * 4
  let gap := Writer.padding last
  let offsets := fieldOffsets 20 (last + gap) (fs.map fragment)
  let vec := words (schemaHead ++ (fs.length :: offsets))
  have n : offsets.length = fs.length := by simp [offsets, vectorLength]
  have size : vec.len = last := by simp [vec, words, Writer.emitWords_length, schemaHead, last, n]; omega
  have parts : bytes = messagePrefix 1 56 0 ++ (vec ++ (KBytes.zeros gap ++ objects fs)) := by
    simp only [bytes, metadataWith, schemaPayloadOf, List.length_map]
    rfl
  obtain ⟨valid, total, aligned⟩ := objects_extent fs flatFields
  have wf : bytes.wf = true := by
    rw [parts]
    exact KBytes.wf_append (by decide +kernel) (KBytes.wf_append (Writer.emitWords_wf _ _) (KBytes.wf_append rfl valid))
  have len : bytes.len = 48 + (last + gap) + (objects fs).len := by
    rw [parts, append_length, append_length, append_length, size, zeros_length,
      show (messagePrefix 1 56 0).len = 48 from rfl]; omega
  have extent : bytes.len = metadataSize ⟨fs⟩ := by
    simp [len, metadataSize, total, schemaPrefixSize, last, gap, Nat.mul_comm, Nat.add_assoc]
  have pad := Writer.padding_aligned last
  change bytes.wf = true ∧ bytes.len = _ ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧ _
  refine ⟨wf, extent, by omega, by unfold gap at len; omega, ?_⟩
  let s := bytes.slice 0 bytes.len
  have slen : s.len = bytes.len := KBytes.len_slice _ _ _
  have ok : s.wf = true := KBytes.wf_slice _ _ _ wf (by simp)
  have small : s.len < 2^31 := by rw [slen, extent]; exact signed
  have h : At s 0 bytes := At.slice wf
  rw [parts] at h
  have v : At s 48 vec := h.right.left
  have split := split_words v
  have counts : At s 64 (words (fs.length :: offsets)) := split.right
  have fits : 68 + fs.length * 4 ≤ s.len := by unfold last at len; omega
  have count : uint s 64 4 = .ok fs.length := counts.word 0 (by simp) (by simp; omega)
  have refs : At s 68 (words offsets) := (split_words (xs := [fs.length]) counts).right
  have entries : At s (48 + (last + gap)) (objects fs) := by
    have payload : At s 48 (vec ++ (KBytes.zeros gap ++ objects fs)) := h.right
    simpa only [size, zeros_length, Nat.add_assoc] using payload.right.right
  have roots := root limits.ipc _ ok (by rw [slen, extent]; exact cap) fits h.left split.left count
  have all := fields fs flatFields ok small 20 (last + gap) limits.depth limits.ipc.fields
    (by unfold last; omega) (by unfold gap; omega) (by omega) refs entries width deep
  change RecursiveSchema.readMessageFor Kind limits s = _
  simp only [RecursiveSchema.readMessageFor, roots, Except.mapError, bind, Except.bind, pure, Except.pure]
  erw [all]

public theorem readSchema_binary (limits : RecursiveSchema.Limits) (schema : RecursiveSchema.Binary.Schema)
    (shapes : ∀ f ∈ schema.fields, ∃ (name : String) (nullable : Bool),
      f = .node name nullable (.wire .int32) [] ∨ f = .node name nullable .binary [])
    (width : schema.fields.length ≤ limits.ipc.fields) (deep : schema.fields ≠ [] → 0 < limits.depth)
    (signed : metadataSize schema < 2^31) (cap : metadataSize schema ≤ limits.ipc.metadataBytes) :
    let bytes := metadataWith id schema
    bytes.wf = true ∧ bytes.len = metadataSize schema ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧
      RecursiveSchema.readMessageFor Kind limits (bytes.slice 0 bytes.len) = .ok schema := by
  refine readSchema_flat limits schema ?_ width deep signed cap
  intro f mem
  obtain ⟨name, n, h | h⟩ := shapes f mem
  · exact ⟨name, n, .int32, h⟩
  · exact ⟨name, n, .binary, h⟩

public theorem readSchema_int64 (limits : RecursiveSchema.Limits) (schema : RecursiveSchema.Binary.Schema)
    (shapes : ∀ f ∈ schema.fields, ∃ (name : String) (nullable : Bool),
      f = .node name nullable (.wire .int64) [])
    (width : schema.fields.length ≤ limits.ipc.fields) (deep : schema.fields ≠ [] → 0 < limits.depth)
    (signed : metadataSize schema < 2^31) (cap : metadataSize schema ≤ limits.ipc.metadataBytes) :
    let bytes := metadataWith id schema
    bytes.wf = true ∧ bytes.len = metadataSize schema ∧ 0 < bytes.len ∧ bytes.len % 8 = 0 ∧
      RecursiveSchema.readMessageFor Kind limits (bytes.slice 0 bytes.len) = .ok schema := by
  refine readSchema_flat limits schema ?_ width deep signed cap
  intro f mem
  obtain ⟨name, n, h⟩ := shapes f mem
  exact ⟨name, n, .int64, h⟩

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.BinarySchema
