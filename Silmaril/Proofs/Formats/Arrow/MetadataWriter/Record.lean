module

public import Silmaril.Formats.Arrow.MetadataWriter.Defs
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Write.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs

/-!
The byte fragments below follow the uncompressed V5 RecordBatch writer.
The parser uses offsets relative to the full padded metadata slice.
All uses of the private FlatBuffers accessors stay inside this proof.
-/

public section

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter
open Wire (words longs halfwords batchSize batchBytes)

/-- Successful little-endian reads inside a fragment survive at its offset. -/
private def At (source : KBytes) (base : Nat) (part : KBytes) : Prop :=
  ∀ off w v, 0 < w → part.readLE off w = some v → source.readLE (base + off) w = some v

private theorem At.slice {s : KBytes} (wf : s.wf = true) : At (s.slice 0 s.len) 0 s := by
  intro off w v _ h
  have bound : off + w ≤ s.len := by unfold KBytes.readLE at h; split at h <;> simp_all
  rw [Nat.zero_add, KBytes.readLE_slice s wf (by simp), ite_eq_left bound, Nat.zero_add]
  exact h

private theorem At.left {s a b : KBytes} {base : Nat} (h : At s base (a ++ b)) : At s base a := by
  intro off w v pos read
  apply h _ _ _ pos
  unfold KBytes.readLE at read ⊢
  split at read <;> try contradiction
  rename_i bound
  rw [ite_eq_left (by change off + w ≤ a.len + b.len; omega)]
  change some (if off + w ≤ a.len then _ else _) = _
  rw [ite_eq_left bound]
  exact read

private theorem At.right {s a b : KBytes} {base : Nat} (h : At s base (a ++ b)) : At s (base + a.len) b := by
  intro off w v pos read
  rw [Nat.add_assoc]
  apply h _ _ _ pos
  unfold KBytes.readLE at read ⊢
  split at read <;> try contradiction
  rename_i bound
  rw [ite_eq_left (by change a.len + off + w ≤ a.len + b.len; omega)]
  change some (if a.len + off + w ≤ a.len then _ else if a.len ≤ a.len + off then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  exact read

private theorem At.get {s a : KBytes} {base : Nat} (h : At s base a) (off w v : Nat)
    (read : a.readLE off w = some v) (pos : 0 < w := by decide) : uint s (base + off) w = .ok v := by
  rw [uint, h off w v pos read]
  rfl

private theorem At.word {s : KBytes} {base w : Nat} {xs : List Nat}
    (h : At s base (Writer.emitWords w xs)) (i : Nat) (lt : i < xs.length) (fits : xs[i] < 256^w) (pos : 0 < w := by decide) :
    uint s (base + w * i) w = .ok xs[i] :=
  h.get _ _ _ ((Writer.readLE_emitWords w xs i lt).trans (by rw [Nat.mod_eq_of_lt fits])) pos

private def pairWords {α : Type} (xs : List α) (a b : α → Nat) : List Nat :=
  xs.flatMap fun x => [a x, b x]

private theorem pair_len {α : Type} (xs : List α) (a b : α → Nat) :
    (pairWords xs a b).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (pairWords xs a b).length + 2 = 2 * (xs.length + 1); omega

private theorem pair_at {α : Type} (xs : List α) (a b : α → Nat) (i : Nat) (lt : i < xs.length) :
    (pairWords xs a b)[2 * i]? = some (a xs[i]) ∧ (pairWords xs a b)[2 * i + 1]? = some (b xs[i]) := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i (by simpa using lt)

private theorem At.long {s : KBytes} {base : Nat} {xs : List Nat}
    (h : At s base (longs xs)) {i v : Nat} (word : xs[i]? = some v) (signed : v < 2^63) :
    natural64 s (base + 8 * i) = .ok v := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp word
  have raw := At.word h i lt (by rw [eq]; omega)
  simp only [natural64, raw, eq, check, signed, decide_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem At.pair {s : KBytes} {base : Nat} {α : Type} {xs : List α} {a b : α → Nat}
    (h : At s base (longs (pairWords xs a b))) (i : Nat) (lt : i < xs.length)
    (bounds : a xs[i] < 2^63 ∧ b xs[i] < 2^63) :
    natural64 s (base + 16 * i) = .ok (a xs[i]) ∧ natural64 s (base + 16 * i + 8) = .ok (b xs[i]) := by
  obtain ⟨first, next⟩ := pair_at xs a b i lt
  constructor
  · rw [show 16 * i = 8 * (2 * i) by omega]
    exact h.long first bounds.1
  · rw [show base + 16 * i + 8 = base + 8 * (2 * i + 1) by omega]
    exact h.long next bounds.2

private theorem read_range {α : Type} (xs : List α) (get : Nat → Except Error α)
    (reads : ∀ i (lt : i < xs.length), get i = .ok xs[i]) :
    (List.range xs.length).mapM get = .ok xs := by
  have loop (n : Nat) (le : n ≤ xs.length) :
      (List.range n).mapM get = .ok (xs.take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.mapM_append, ih (by omega), List.take_succ_eq_append_getElem (by omega)]
      rw [List.mapM_cons, reads n (by omega)]
      rfl
  simpa using loop xs.length (Nat.le_refl _)

private def msgHead : KBytes :=
  words [24, halfwords 12 24, halfwords 4 6, halfwords 8 16, 0, 0, 20, halfwords 4 3, 32, 0]

private def batchHead : KBytes :=
  words [halfwords 10 24, halfwords 8 16, 20, 0, 16, 0]

/-- Subtrees in the exact slice passed to the metadata reader. -/
private structure Fragments (s : KBytes) (r : RecordBatch) (body : Nat) : Prop where
  msg : At s 0 msgHead
  bodyLen : At s 40 (longs [body])
  record : At s 48 batchHead
  rows : At s 72 (longs [r.rowCount])
  offsets : At s 80 (words [12, 16 + 16 * r.nodes.length, 0, r.nodes.length])
  nodes : At s 96 (longs (pairWords r.nodes FieldNode.length FieldNode.nullCount))
  count : At s (96 + 16 * r.nodes.length) (words [0, r.buffers.length])
  buffers : At s (104 + 16 * r.nodes.length) (longs (pairWords r.buffers Buffer.offset Buffer.length))

private theorem append_len (a b : KBytes) : (a ++ b).len = a.len + b.len := rfl

private theorem fragments {r : RecordBatch} {body : Nat} (wf : (batchBytes r body).wf = true) :
    Fragments ((batchBytes r body).slice 0 (batchBytes r body).len) r body := by
  have whole := At.slice wf
  let s := (batchBytes r body).slice 0 (batchBytes r body).len
  change At s 0 ((msgHead ++ longs [body]) ++ (batchHead ++ (longs [r.rowCount] ++
    (words [12, 16 + 16 * r.nodes.length, 0, r.nodes.length] ++
    (longs (pairWords r.nodes FieldNode.length FieldNode.nullCount) ++
    (words [0, r.buffers.length] ++ longs (pairWords r.buffers Buffer.offset Buffer.length))))))) at whole
  have record := whole.right
  have vectors := record.right.right
  have desc := vectors.right.right
  refine ⟨whole.left.left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact whole.left.right
  · exact record.left
  · exact record.right.left
  · exact vectors.left
  · simpa [append_len, batchHead, msgHead, words, longs, Writer.emitWords_length] using vectors.right.left
  · simpa [append_len, batchHead, msgHead, words, longs, Writer.emitWords_length,
      pair_len, ← Nat.mul_assoc] using desc.left
  · simpa [append_len, batchHead, msgHead, words, longs, Writer.emitWords_length,
      pair_len, ← Nat.mul_assoc, Nat.add_right_comm] using desc.right

private structure Bounds (l : Limits) (r : RecordBatch) (body : Nat) : Prop where
  bodyLength : body < 2^63
  rows : r.rowCount < 2^63
  rowLimit : r.rowCount ≤ l.rows
  nodeLimit : r.nodes.length ≤ l.fields
  bufferLimit : r.buffers.length ≤ 3 * l.fields
  nodes : ∀ x ∈ r.nodes, x.length < 2^63 ∧ x.nullCount < 2^63
  buffers : ∀ x ∈ r.buffers, x.offset < 2^63 ∧ x.length < 2^63

private theorem bounds {l : Limits} {r : RecordBatch} {body : Nat}
    (domain : checkDomain l ⟨.recordBatch r, body⟩ = .ok ()) : Bounds l r body := by
  simp [checkDomain, bind, Except.bind] at domain
  repeat' first | contradiction | split at domain
  rename_i _ _ _ counts signed
  simp at counts signed
  exact ⟨by omega, by omega, by omega, counts.1, counts.2, signed.1, signed.2⟩

private theorem read_vectors {s : KBytes} {r : RecordBatch} {body : Nat} {l : Limits}
    (h : Fragments s r body) (fits : Bounds l r body) :
    (List.range r.nodes.length).mapM (readNodeAt s 96) = .ok r.nodes ∧
      (List.range r.buffers.length).mapM (readBufferAt s (104 + 16 * r.nodes.length)) = .ok r.buffers := by
  constructor
  · apply read_range
    intro i lt
    obtain ⟨a, b⟩ := h.nodes.pair i lt (fits.nodes _ (List.getElem_mem lt))
    simp only [readNodeAt, a, b, bind, Except.bind, pure, Except.pure]
  · apply read_range
    intro i lt
    obtain ⟨a, b⟩ := h.buffers.pair i lt (fits.buffers _ (List.getElem_mem lt))
    simp only [readBufferAt, a, b, bind, Except.bind, pure, Except.pure]

private def msgTable : Table := ⟨24, 48, 4, 4⟩
private def recTable : Table := ⟨64, 88, 48, 3⟩

variable {s : KBytes} {l : Limits} {r : RecordBatch} {body : Nat}

private theorem tables (h : Fragments s r body) (size : 104 ≤ s.len) :
    table s 24 = .ok msgTable ∧ table s 64 = .ok recTable := by
  have md : uint s 24 4 = .ok 20 := h.msg.get 24 4 20 (by decide +kernel)
  have mv : uint s 4 2 = .ok 12 := h.msg.get 4 2 12 (by decide +kernel)
  have ms : uint s 6 2 = .ok 24 := h.msg.get 6 2 24 (by decide +kernel)
  have rd : uint s 64 4 = .ok 16 := h.record.get 16 4 16 (by decide +kernel)
  have rv : uint s 48 2 = .ok 10 := h.record.get 0 2 10 (by decide +kernel)
  have rs : uint s 50 2 = .ok 24 := h.record.get 2 2 24 (by decide +kernel)
  simp [table, md, mv, ms, rd, rv, rs, bind, Except.bind, pure, Except.pure, check, msgTable, recTable,
    show 16 ≤ s.len by omega, show 48 ≤ s.len by omega, show 58 ≤ s.len by omega, show 88 ≤ s.len by omega]

private theorem message_parts (h : Fragments s r body) (wf : s.wf = true)
    (size : 104 ≤ s.len) (cap : s.len ≤ l.metadataBytes) (signed : body < 2^63) :
    messageParts l s = .ok (3, recTable, body) := by
  obtain ⟨root, record⟩ := tables h size
  have start : uint s 0 4 = .ok 24 := h.msg.get 0 4 24 (by decide +kernel)
  have v : uint s 8 2 = .ok 4 := h.msg.get 8 2 4 (by decide +kernel)
  have t : uint s 10 2 = .ok 6 := h.msg.get 10 2 6 (by decide +kernel)
  have p : uint s 12 2 = .ok 8 := h.msg.get 12 2 8 (by decide +kernel)
  have b : uint s 14 2 = .ok 16 := h.msg.get 14 2 16 (by decide +kernel)
  have version : uint s 28 2 = .ok 4 := h.msg.get 28 2 4 (by decide +kernel)
  have tag : uint s 30 1 = .ok 3 := h.msg.get 30 1 3 (by decide +kernel)
  have payload : uint s 32 4 = .ok 32 := h.msg.get 32 4 32 (by decide +kernel)
  have len : uint s 40 8 = .ok body := h.bodyLen.word 0 (by simp) (by simp; omega)
  simp [messageParts, target, check, tableShape, scalar, slot, reference, emptyVector, vector, require,
    wf, Nat.not_lt.mpr cap, start, root, record, msgTable, recTable, v, t, p, b, version, tag, payload,
    len, Nat.not_le.mpr signed, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem vectors (h : Fragments s r body) (fits : Bounds l r body)
    (size : s.len = batchSize r.nodes.length r.buffers.length) (signed : s.len < 2^31) :
    batchVectors l s recTable =
      .ok ⟨r.rowCount, 96, r.nodes.length, 104 + 16 * r.nodes.length, r.buffers.length⟩ := by
  unfold batchSize at size
  have rslot : uint s 52 2 = .ok 8 := h.record.get 4 2 8 (by decide +kernel)
  have nslot : uint s 54 2 = .ok 16 := h.record.get 6 2 16 (by decide +kernel)
  have bslot : uint s 56 2 = .ok 20 := h.record.get 8 2 20 (by decide +kernel)
  have rows : uint s 72 8 = .ok r.rowCount :=
    h.rows.word 0 (by simp) (by simp; have := fits.rows; omega)
  have nref : uint s 80 4 = .ok 12 := h.offsets.word 0 (by simp) (by simp)
  have bref : uint s 84 4 = .ok (16 + 16 * r.nodes.length) :=
    h.offsets.word 1 (by simp) (by simp; omega)
  have ncount : uint s 92 4 = .ok r.nodes.length := h.offsets.word 3 (by simp) (by simp; omega)
  have bcount : uint s (100 + 16 * r.nodes.length) 4 = .ok r.buffers.length := by
    rw [show 100 + 16 * r.nodes.length = 96 + 16 * r.nodes.length + 4 * 1 by omega]
    exact h.count.word 1 (by simp) (by simp; omega)
  have start : 84 + (16 + 16 * r.nodes.length) = 100 + 16 * r.nodes.length := by omega
  have first : 100 + 16 * r.nodes.length + 4 = 104 + 16 * r.nodes.length := by omega
  simp [batchVectors, tableShape, scalar, slot, recTable, rslot, nslot, bslot, rows, fits.rows,
    Nat.not_lt.mpr fits.rowLimit, vector, reference, target, check, nref, bref, ncount, bcount,
    start, first, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    show 4 ≤ 16 + 16 * r.nodes.length by omega, show 16 + 16 * r.nodes.length < 2^31 by omega,
    show 96 + r.nodes.length * 16 ≤ s.len by omega,
    show (100 + 16 * r.nodes.length) % 4 = 0 by omega, show (104 + 16 * r.nodes.length) % 8 = 0 by omega,
    show 104 + 16 * r.nodes.length + r.buffers.length * 16 ≤ s.len by omega]

private theorem read_record (h : Fragments s r body) (fits : Bounds l r body)
    (size : s.len = batchSize r.nodes.length r.buffers.length) (signed : s.len < 2^31) :
    batch l s recTable = .ok r := by
  obtain ⟨nodes, buffers⟩ := read_vectors h fits
  unfold batch
  rw [vectors h fits size signed]
  simp [Nat.not_lt.mpr fits.nodeLimit, Nat.not_lt.mpr fits.bufferLimit, noTable, reference, slot,
    recTable, emptyVector, vector, nodes, buffers, bind, Except.bind, pure, Except.pure]

theorem readMessage_record_of_serialize {limits : Limits} {record : RecordBatch} {length : Nat} {bytes : KBytes}
    (serialized : serialize limits ⟨.recordBatch record, length⟩ = .ok bytes) :
    readMessage limits (bytes.slice 0 bytes.len) = .ok ⟨.recordBatch record, length⟩ := by
  obtain ⟨wf, size, signed, cap⟩ := serialize_extent serialized
  cases domain : checkDomain limits ⟨.recordBatch record, length⟩ with
  | error cause => simp [serialize, domain] at serialized
  | ok u =>
    cases u
    have fits := bounds domain
    have eq : bytes = batchBytes record length := by
      simp only [serialize, domain, ← size, Nat.not_le.mpr signed, Nat.not_lt.mpr cap, ↓reduceIte] at serialized
      exact (Except.ok.inj serialized).symm
    subst bytes
    let s := (batchBytes record length).slice 0 (batchBytes record length).len
    have full := KBytes.len_slice (batchBytes record length) 0 (batchBytes record length).len
    have extent : s.len = batchSize record.nodes.length record.buffers.length := full.trans size
    have fr := fragments wf
    have msg := message_parts (l := limits) fr (KBytes.wf_slice _ _ _ wf (by simp))
      (by change 104 ≤ s.len; rw [extent]; unfold batchSize; omega) (by rwa [full]) fits.bodyLength
    have payload := read_record fr fits extent (by rwa [full])
    simp only [readMessage, msg, payload, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record
