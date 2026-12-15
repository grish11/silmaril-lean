module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Defs
public import Silmaril.Formats.Parquet.Page.Checksum.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Levels
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet
open ListPage ListPage.V2Plain

variable {l : ListPage.Limits} {i : Page.DataV2} {body : Bytes} {rows : List Row}

private theorem word_size (xs : List Int32) : (Plain.encodeInt32 xs).length = 4 * xs.length := by
  simp only [Plain.encodeInt32, Plain.encodeWords, Bytes.length_ofList]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, Plain.writeUInt32Word, KBytes.length_unpack]
    simp [Nat.mul_add, Nat.add_comm]

public theorem body_size (w : Body l i body rows) :
    body.length = i.repetitionBytes + i.definitionBytes + 4 * (i.numValues - i.numNulls) := by
  obtain ⟨r, d, s, hr, hd, split, levels⟩ := w.sections
  have count := w.nullCount
  rw [← Bytes.length_toList, split, List.length_append, List.length_append,
    Bytes.length_toList, Bytes.length_toList, Bytes.length_toList, hr, hd, levels.plain, word_size]
  omega

public theorem decode_eq {es : List Event} {r d s : Bytes}
    (cap : i.numRows ≤ l.maxRows) (count : es.length = i.numValues)
    (hr : r.length = i.repetitionBytes) (hd : d.length = i.definitionBytes)
    (split : body.toList = r.toList ++ d.toList ++ s.toList)
    (levels : Sections l.levels r d s es) :
    decode l i body = (assemble i es).map (fun rs => (es, rs)) := by
  have size : i.repetitionBytes + i.definitionBytes ≤ body.length := by
    rw [← Bytes.length_toList, split]
    simp only [List.length_append, Bytes.length_toList, hr, hd]
    omega
  have slots := sections (l := l) levels
  rw [count] at slots
  simp only [decode, Nat.not_lt.mpr cap, Nat.not_lt.mpr size, ↓reduceIte]
  simp only [split,
    List.append_assoc, ← hr, ← hd, ← Bytes.length_toList, List.take_left, List.drop_left,
    Bytes.ofList_toList, slots, Except.mapError, bind, Except.bind]
  cases assemble i es <;> rfl

public theorem decode_body (w : Body l i body rows) :
    decode l i body = .ok (rows.flatMap rowEvents, rows) := by
  obtain ⟨r, d, s, hr, hd, split, levels⟩ := w.sections
  rw [decode_eq w.rowCap w.slotCount hr hd split levels]
  simp [assemble, reconstruct_rows, w.rowCount, w.nullCount, Except.mapError, bind, Except.bind, Except.map]
  rfl

variable {framing : Page.Limits} {src : Bytes} {chunk : Footer.Span} {pos : Nat} {f : Page.Frame}

public theorem read_eq (inside : chunk.stop ≤ src.length)
    (wire : Page.HeaderWire.WireFrame framing src chunk pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize) :
    read framing l 0 src chunk pos = do
      let status ← (Page.Checksum.verify l.maxBodyBytes src f).mapError Failure.checksum
      let (es, rs) ← decode l i (Page.Checksum.payloadBytes src f)
      return ⟨f, status, es, rs⟩ := by
  simp [ListPage.V2Plain.read, Page.HeaderWire.readPage_wire inside wire, kind, plain, sizes, Except.mapError, bind, Except.bind]

public theorem read_page (inside : chunk.stop ≤ src.length)
    (wire : Page.HeaderWire.WireFrame framing src chunk pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.maxBodyBytes)
    (crc : ∀ c ∈ f.value.crc, Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList = c)
    (w : Body l i (Page.Checksum.payloadBytes src f) rows) :
    read framing l 0 src chunk pos =
      .ok ⟨f, f.value.crc.elim .absent .valid, rows.flatMap rowEvents, rows⟩ ∧
    f.payload.stop = pos + (f.header.stop - f.header.start) +
      i.repetitionBytes + i.definitionBytes + 4 * (i.numValues - i.numNulls) ∧
    pos < f.payload.stop ∧ f.payload.stop ≤ chunk.stop := by
  have extent := Page.Checksum.payloadWithin_of_frameWithin wire.within inside
  have verified : Page.Checksum.verify l.maxBodyBytes src f = .ok (f.value.crc.elim .absent .valid) := by
    cases h : f.value.crc with
    | none => exact Page.Checksum.verify_absent_iff.mpr ⟨cap, extent, h⟩
    | some c => exact Page.Checksum.verify_valid_iff.mpr ⟨cap, extent, h, crc c h⟩
  constructor
  · rw [read_eq inside wire kind plain sizes, verified, decode_body w]
    rfl
  · have len := (Page.Checksum.payload_exact extent).2.symm.trans (body_size w)
    obtain ⟨_, start, progress, adjacent, width, stop⟩ := wire.within
    omega

end Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain
