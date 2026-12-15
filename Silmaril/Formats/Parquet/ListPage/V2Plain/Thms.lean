module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Defs
public import Silmaril.Formats.Parquet.Page.Checksum.Thms
public import Silmaril.Formats.Parquet.ListPage.Thms
import Silmaril.Formats.Compression.Checksum.Thms
import Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Levels
import Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Page

public section

namespace Silmaril.Formats.Parquet.ListPage.V2Plain

/-- Recover the ordered events without assuming a successful level or scalar read. -/
theorem sections {l : ListPage.Limits} {rep defn words : Bytes} {es : List Event}
    (w : Sections l.levels rep defn words es) :
    decodeSections l es.length rep defn words = .ok es :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.sections w

/-- Complete rows may follow any earlier state, closing its active list on the next start. -/
theorem feed_rows (s : State) (rows : List Row) :
    ∃ t, s.feed (rows.flatMap rowEvents) = .ok t ∧ t.finish = s.finish ++ rows :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.feed_rows s rows

/-- The complete ordered rows and their canonical slots determine one another. -/
theorem reconstruct_iff {es : List Event} {rows : List Row} :
    reconstruct es = .ok rows ↔ rows.flatMap rowEvents = es :=
  ⟨ListPage.reconstruct_wire, fun eq => eq ▸
    Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.reconstruct_rows rows⟩

variable {l : ListPage.Limits} {i : Page.DataV2} {body : Bytes} {rows : List Row}

/-- Both raw level sections precede exactly four bytes per present element. -/
theorem body_size (w : Body l i body rows) :
    body.length = i.repetitionBytes + i.definitionBytes + 4 * (i.numValues - i.numNulls) :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.body_size w

/-- Independent slots determine the result even when row assembly or count checks fail. -/
theorem decode_eq {es : List Event} {r d s : Bytes}
    (cap : i.numRows ≤ l.maxRows) (count : es.length = i.numValues)
    (hr : r.length = i.repetitionBytes) (hd : d.length = i.definitionBytes)
    (split : body.toList = r.toList ++ d.toList ++ s.toList)
    (levels : Sections l.levels r d s es) :
    decode l i body = (assemble i es).map (fun rs => (es, rs)) :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.decode_eq cap count hr hd split levels

/-- A body witness gives the complete slots and rows of this page. -/
theorem decode_body (w : Body l i body rows) :
    decode l i body = .ok (rows.flatMap rowEvents, rows) :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.decode_body w

/-- A continuation cannot borrow an active list from the preceding page. -/
theorem leading_next (x : Option Int32) (rest : List Event) :
    assemble i (.next x :: rest) = .error (.page .continuationWithoutList) := by
  simp [assemble, ListPage.reconstruct_continuation, Except.mapError, bind, Except.bind]

variable {framing : Page.Limits} {src : Bytes} {chunk : Footer.Span} {pos : Nat} {f : Page.Frame}

/-- At a codec-0 PLAIN V2 frame the checksum gate precedes the section and row checks. -/
theorem read_eq (inside : chunk.stop ≤ src.length)
    (wire : Page.HeaderWire.WireFrame framing src chunk pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize) :
    read framing l 0 src chunk pos = do
      let status ← (Page.Checksum.verify l.maxBodyBytes src f).mapError Failure.checksum
      let (es, rs) ← decode l i (Page.Checksum.payloadBytes src f)
      return ⟨f, status, es, rs⟩ :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.read_eq inside wire kind plain sizes

/-- Independent Compact bytes, checksum evidence and complete rows suffice at any
original cursor. The returned stop includes the header and leaves the suffix untouched. -/
theorem read_page (inside : chunk.stop ≤ src.length)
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
    pos < f.payload.stop ∧ f.payload.stop ≤ chunk.stop :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.read_page inside wire kind plain sizes cap crc w

/-- A wrong stored-body digest precludes readback regardless of the level or value bytes. -/
theorem crc_mismatch (inside : chunk.stop ≤ src.length)
    (wire : Page.HeaderWire.WireFrame framing src chunk pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.maxBodyBytes) {c : UInt32} (declared : f.value.crc = some c)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList ≠ c) :
    read framing l 0 src chunk pos =
      .error (.checksum (.mismatch c (Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList))) := by
  rw [read_eq inside wire kind plain sizes, Page.Checksum.verify_mismatch_iff.mpr
    ⟨cap, Page.Checksum.payloadWithin_of_frameWithin wire.within inside, declared, rfl, wrong⟩]
  rfl

/-- A one-bit change anywhere in the checked stored body is detected with
the original digest. No assumption about the altered slot stream is needed. -/
theorem crc_flip (inside : chunk.stop ≤ src.length)
    (wire : Page.HeaderWire.WireFrame framing src chunk pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.maxBodyBytes) (original : List UInt8)
    (declared : f.value.crc = some (Compression.crc32Spec original))
    {p b : Nat} (hp : p < original.length) (hb : b < 8)
    (changed : (Page.Checksum.payloadBytes src f).toList = original.modify p (· ^^^ UInt8.ofNat (2 ^ b))) :
    read framing l 0 src chunk pos = .error (.checksum (.mismatch
      (Compression.crc32Spec original) (Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList))) := by
  apply crc_mismatch inside wire kind plain sizes cap declared
  rw [changed]
  exact Compression.crc32Spec_flip_ne original hp hb

end Silmaril.Formats.Parquet.ListPage.V2Plain
