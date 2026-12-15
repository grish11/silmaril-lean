module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Keys
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Alignment
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Chunks

/-! Independent admission at each original leaf span. The shared MAP
shape is compared by row ordinal after both siblings finish. -/

public section

namespace Silmaril.Formats.Parquet.MapPage.V2Plain

open ListPage (Event rowEvents)
open ListPage.V2Plain (Result)

theorem sections {l : Hybrid.Limits} {r d s : Bytes} {es : List Event}
    (w : KeySections l r d s es) : keySections l es.length r d s = .ok es :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.sections w

/-- The two-bit stream still reserves level 3 for values. Keys must refuse it. -/
theorem high_definition {l : Hybrid.Limits} {r d s : Bytes} {n : Nat} {rs ds : List Nat}
    (count : n < Hybrid.runLimit) (slots : n ≤ l.values) (rep : r.length ≤ l.bytes)
    (defn : d.length ≤ l.bytes) (rw_ : Hybrid.Wire 1 n r.toList rs)
    (dw : Hybrid.Wire 2 n d.toList ds) (bad : 3 ∈ ds) :
    keySections l n r d s = .error .levelPair :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.high_definition count slots rep defn rw_ dw bad

section
variable {l : ListPage.Limits} {i : Page.DataV2} {body : Bytes} {rs : List ListPage.Row}

theorem body_size {side : Side} (w : Body side l i body rs) :
    body.length = i.repetitionBytes + i.definitionBytes + 4 * (i.numValues - i.numNulls) :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.body_size w

theorem decode (w : KeyBody l i body rs) : decodeKeys l i body = .ok (rs.flatMap rowEvents, rs) :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.decode w

end

theorem align_iff {ks vs : List ListPage.Row} {out : List Row} :
    align ks vs = some out ↔ ks = out.map keys ∧ vs = out.map values :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.align_iff

theorem align_exists (ks vs : List ListPage.Row) (required : ∀ row ∈ ks, none ∉ row.getD []) :
    (∃ out, align ks vs = some out) ↔ ks.map shape = vs.map shape :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.align_exists ks vs required

theorem last_wins (k : Int32) (v : Option Int32) (before after : List Entry)
    (last : ∀ e ∈ after, e.1 ≠ k) :
    lookup k (before ++ (k, v) :: after) = some v :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.last_wins k v before after last

theorem missing_iff (k : Int32) (xs : List Entry) :
    lookup k xs = none ↔ ∀ e ∈ xs, e.1 ≠ k :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.missing_iff k xs

variable {side : Side} {src : Bytes} {l : Leaf} {pos : Nat} {f : Page.Frame} {i : Page.DataV2}

theorem crc_mismatch (inside : l.span.stop ≤ src.length)
    (w : Page.HeaderWire.WireFrame l.framing src l.span pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.page.maxBodyBytes) {digest : UInt32}
    (declared : f.value.crc = some digest)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList ≠ digest) :
    readPage side src l pos =
      .error (.checksum (.mismatch digest (Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList))) :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.crc_mismatch inside w kind plain sizes cap declared wrong

theorem frame {x : Result} (inside : l.span.stop ≤ src.length) (w : Frame side src l pos x) :
    readPage side src l pos = .ok x ∧ pos < x.frame.payload.stop ∧ x.frame.payload.stop ≤ l.span.stop ∧
      ∃ info, x.frame.value.kind = .dataV2 info ∧
        x.rows.length = info.numRows ∧ x.events.length = info.numValues ∧
        x.frame.payload.stop = pos + (x.frame.header.stop - x.frame.header.start) +
          info.repetitionBytes + info.definitionBytes + 4 * (info.numValues - info.numNulls) :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.frame inside w

variable {ps : Pages}

/-- The cursor for a page depends only on preceding frames of its own leaf. -/
theorem page_at (w : Chunk side src l ps) (j : Nat) (hj : j < ps.length) :
    Frame side src l ((ps.take j).foldl (fun _ x => x.frame.payload.stop) l.span.start) ps[j] :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.page_at w.chain j hj

/-- Each leaf keeps its frames and cuts and reaches exactly its own stop. -/
theorem chunk (w : Chunk side src l ps) :
    readChunk side src l = .ok ps ∧ slots ps = (rows ps).flatMap ListPage.rowEvents ∧
      ps.foldl (fun _ x => x.frame.payload.stop) l.span.start = l.span.stop :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.chunk w

variable {key value : Leaf} {ks vs : Pages}

theorem required_keys (k : Chunk .key src key ks) : ∀ row ∈ rows ks, none ∉ row.getD [] :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.required_keys k

/-- Independent sibling partitions recover exactly the common ordered entries. -/
theorem pair_iff (k : Chunk .key src key ks) (v : Chunk .value src value vs) {out : List Row} :
    readPair src key value = .ok out ↔ rows ks = out.map keys ∧ rows vs = out.map values :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.pair_iff k v

theorem alignment_error (k : Chunk .key src key ks) (v : Chunk .value src value vs) :
    readPair src key value = .error .alignment ↔
      ¬ ∃ out : List Row, rows ks = out.map keys ∧ rows vs = out.map values :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.alignment_error k v

/-- Even with matching totals, the nullness and entry count of every row must agree. -/
theorem shape_error (k : Chunk .key src key ks) (v : Chunk .value src value vs) :
    readPair src key value = .error .alignment ↔ (rows ks).map shape ≠ (rows vs).map shape :=
  Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.shape_error k v

end Silmaril.Formats.Parquet.MapPage.V2Plain
