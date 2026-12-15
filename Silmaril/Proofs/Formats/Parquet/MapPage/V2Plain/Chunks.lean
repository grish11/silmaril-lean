module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Keys
import Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Alignment
import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain

open Silmaril.Formats Parquet MapPage.V2Plain
open ListPage.V2Plain (Result Failure)

variable {side : Side} {src : Bytes} {l : Leaf} {pos : Nat} {f : Page.Frame} {i : Page.DataV2}

private theorem read_key (inside : l.span.stop ≤ src.length)
    (w : Page.HeaderWire.WireFrame l.framing src l.span pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize) :
    readPage .key src l pos = do
      let status ← (Page.Checksum.verify l.page.maxBodyBytes src f).mapError Failure.checksum
      let (es, rs) ← decodeKeys l.page i (Page.Checksum.payloadBytes src f)
      return ⟨f, status, es, rs⟩ := by
  simp [readPage, Page.HeaderWire.readPage_wire inside w, kind, plain, sizes, Except.mapError, bind, Except.bind]

public theorem crc_mismatch (inside : l.span.stop ≤ src.length)
    (w : Page.HeaderWire.WireFrame l.framing src l.span pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.page.maxBodyBytes) {digest : UInt32}
    (declared : f.value.crc = some digest)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList ≠ digest) :
    readPage side src l pos =
      .error (.checksum (.mismatch digest (Compression.crc32Spec (Page.Checksum.payloadBytes src f).toList))) := by
  cases side with
  | value => exact ListPage.V2Plain.crc_mismatch inside w kind plain sizes cap declared wrong
  | key =>
    rw [read_key inside w kind plain sizes, Page.Checksum.verify_mismatch_iff.mpr
      ⟨cap, Page.Checksum.payloadWithin_of_frameWithin w.within inside, declared, rfl, wrong⟩]
    rfl

public theorem frame {x : Result} (inside : l.span.stop ≤ src.length) (w : Frame side src l pos x) :
    readPage side src l pos = .ok x ∧ pos < x.frame.payload.stop ∧ x.frame.payload.stop ≤ l.span.stop ∧
      ∃ info, x.frame.value.kind = .dataV2 info ∧
        x.rows.length = info.numRows ∧ x.events.length = info.numValues ∧
        x.frame.payload.stop = pos + (x.frame.header.stop - x.frame.header.start) +
          info.repetitionBytes + info.definitionBytes + 4 * (info.numValues - info.numNulls) := by
  obtain ⟨info, kind, plain, body⟩ := w.body
  have extent := Page.Checksum.payloadWithin_of_frameWithin w.wire.within inside
  have len := (Page.Checksum.payload_exact extent).2.symm.trans (body_size body)
  obtain ⟨_, start, progress, adjacent, width, stop⟩ := w.wire.within
  refine ⟨?_, by omega, stop, info, kind, ?_, ?_, by omega⟩
  · cases side with
    | value =>
      have ok := (ListPage.V2Plain.read_page inside w.wire kind plain w.sizes w.cap w.crc body).1
      rw [← w.status, ← w.events] at ok
      exact ok
    | key =>
      have check : Page.Checksum.verify l.page.maxBodyBytes src x.frame = .ok x.checksum := by
        rw [w.status]
        cases h : x.frame.value.crc with
        | none => exact Page.Checksum.verify_absent_iff.mpr ⟨w.cap, extent, h⟩
        | some c => exact Page.Checksum.verify_valid_iff.mpr ⟨w.cap, extent, h, w.crc c h⟩
      rw [read_key inside w.wire kind plain w.sizes, check, decode body, ← w.events]
      rfl
  · cases side <;> exact body.rowCount
  · rw [w.events]
    cases side <;> exact body.slotCount

variable {ps : Pages}

private theorem walk (inside : l.span.stop ≤ src.length) (chain : Chain side src l pos ps)
    (fuel : Nat) (enough : ps.length ≤ fuel) : pages side src l pos fuel = .ok ps := by
  induction chain generalizing fuel with
  | done => cases fuel <;> simp [pages, pure, Except.pure]
  | @page pos x xs here rest ih =>
    obtain ⟨one, lt, bound, _⟩ := frame inside here
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have more := ih n (by simpa using enough)
      simp [pages, Nat.ne_of_lt (Nat.lt_of_lt_of_le lt bound), one, more, Except.mapError,
        bind, Except.bind, pure, Except.pure]

public theorem page_at (w : Chain side src l pos ps) (j : Nat) (hj : j < ps.length) :
    Frame side src l ((ps.take j).foldl (fun _ x => x.frame.payload.stop) pos) ps[j] := by
  induction w generalizing j with
  | done => simp at hj
  | page here _ ih =>
    cases j with
    | zero => exact here
    | succ j => exact ih j (by simpa using hj)

private theorem chain_slots (w : Chain side src l pos ps) :
    slots ps = (rows ps).flatMap ListPage.rowEvents := by
  induction w with
  | done => rfl
  | page h _ ih => simpa [slots, rows, List.flatMap_append, h.events] using ih

public theorem chunk (w : Chunk side src l ps) :
    readChunk side src l = .ok ps ∧ slots ps = (rows ps).flatMap ListPage.rowEvents ∧
      ps.foldl (fun _ x => x.frame.payload.stop) l.span.start = l.span.stop := by
  have end_ {p xs} (chain : Chain side src l p xs) :
      xs.foldl (fun _ x => x.frame.payload.stop) p = l.span.stop := by
    induction chain with
    | done => rfl
    | page _ _ ih => exact ih
  refine ⟨?_, chain_slots w.chain, end_ w.chain⟩
  rw [readChunk, ite_eq_left ⟨w.positive, w.inside⟩]
  exact walk w.inside w.chain _ w.cap

variable {key value : Leaf} {ks vs : Pages}

private theorem combine (k : Chunk .key src key ks) (v : Chunk .value src value vs) :
    readPair src key value = (align (rows ks) (rows vs)).elim (.error .alignment) .ok := by
  simp only [readPair, (chunk k).1, (chunk v).1, bind, Except.bind]
  cases align (rows ks) (rows vs) <;> rfl

public theorem pair_iff (k : Chunk .key src key ks) (v : Chunk .value src value vs) {out : List Row} :
    readPair src key value = .ok out ↔ rows ks = out.map keys ∧ rows vs = out.map values := by
  rw [combine k v, ← align_iff]
  cases align (rows ks) (rows vs) <;> simp

public theorem alignment_error (k : Chunk .key src key ks) (v : Chunk .value src value vs) :
    readPair src key value = .error .alignment ↔
      ¬ ∃ out : List Row, rows ks = out.map keys ∧ rows vs = out.map values := by
  rw [combine k v]
  simp only [← align_iff]
  cases align (rows ks) (rows vs) <;> simp

public theorem required_keys (k : Chunk .key src key ks) : ∀ row ∈ rows ks, none ∉ row.getD [] := by
  have all {p xs} (w : Chain .key src key p xs) : ∀ row ∈ rows xs, none ∉ row.getD [] := by
    induction w with
    | done => simp [rows]
    | @page p x xs here _ ih =>
      intro row mem
      change row ∈ x.rows ++ rows xs at mem
      rcases List.mem_append.mp mem with one | later
      · obtain ⟨_, _, _, body⟩ := here.body
        obtain ⟨_, _, _, _, _, _, sections⟩ := body.sections
        have first : ListPage.Event.first none ∉ ListPage.rowEvents row :=
          fun h => sections.required.1 (List.mem_flatMap.mpr ⟨row, one, h⟩)
        have next : ListPage.Event.next none ∉ ListPage.rowEvents row :=
          fun h => sections.required.2 (List.mem_flatMap.mpr ⟨row, one, h⟩)
        cases row with
        | none => simp
        | some es => cases es <;> simp_all [ListPage.rowEvents]
      · exact ih row later
  exact all k.chain

public theorem shape_error (k : Chunk .key src key ks) (v : Chunk .value src value vs) :
    readPair src key value = .error .alignment ↔ (rows ks).map shape ≠ (rows vs).map shape := by
  rw [alignment_error k v]
  simp only [← align_iff, align_exists _ _ (required_keys k)]

end Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain
