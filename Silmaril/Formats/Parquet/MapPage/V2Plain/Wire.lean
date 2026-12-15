module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Defs
public import Silmaril.Formats.Compression.Checksum.CRC32Spec

/-! Independent original-byte evidence for each sibling. There is no
relation between the two page partitions. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapPage.V2Plain

open ListPage (Event rowEvents)
open ListPage.V2Plain (repetitions present Result)

def keyDefinition : Event → Nat
  | .nullList => 0
  | .emptyList => 1
  | .first _ | .next _ => 2

structure KeySections (l : Hybrid.Limits) (rep defn words : Bytes) (es : List Event) : Prop where
  count : es.length < Hybrid.runLimit
  slots : es.length ≤ l.values
  repCap : rep.length ≤ l.bytes
  defCap : defn.length ≤ l.bytes
  reps : Hybrid.Wire 1 es.length rep.toList (repetitions es)
  defs : Hybrid.Wire 2 es.length defn.toList (es.map keyDefinition)
  required : .first none ∉ es ∧ .next none ∉ es
  plain : words = Plain.encodeInt32 (present es)

structure KeyBody (l : ListPage.Limits) (i : Page.DataV2) (body : Bytes) (rs : List ListPage.Row) : Prop where
  rowCap : i.numRows ≤ l.maxRows
  rowCount : rs.length = i.numRows
  slotCount : (rs.flatMap rowEvents).length = i.numValues
  nullCount : (present (rs.flatMap rowEvents)).length + i.numNulls = i.numValues
  sections : ∃ r d s : Bytes, r.length = i.repetitionBytes ∧ d.length = i.definitionBytes ∧
    body.toList = r.toList ++ d.toList ++ s.toList ∧ KeySections l.levels r d s (rs.flatMap rowEvents)

def Body : Side → ListPage.Limits → Page.DataV2 → Bytes → List ListPage.Row → Prop
  | .key => KeyBody
  | .value => ListPage.V2Plain.Body

structure Frame (side : Side) (src : Bytes) (l : Leaf) (pos : Nat) (x : Result) : Prop where
  wire : Page.HeaderWire.WireFrame l.framing src l.span pos x.frame
  sizes : x.frame.value.uncompressedSize = x.frame.value.compressedSize
  cap : x.frame.value.compressedSize ≤ l.page.maxBodyBytes
  crc : ∀ c ∈ x.frame.value.crc, Compression.crc32Spec (Page.Checksum.payloadBytes src x.frame).toList = c
  status : x.checksum = x.frame.value.crc.elim .absent .valid
  events : x.events = x.rows.flatMap rowEvents
  body : ∃ i, x.frame.value.kind = .dataV2 i ∧ i.encoding = 0 ∧
    Body side l.page i (Page.Checksum.payloadBytes src x.frame) x.rows

inductive Chain (side : Side) (src : Bytes) (l : Leaf) : Nat → Pages → Prop
  | done : Chain side src l l.span.stop []
  | page {pos x ps} (here : Frame side src l pos x)
      (rest : Chain side src l x.frame.payload.stop ps) : Chain side src l pos (x :: ps)

structure Chunk (side : Side) (src : Bytes) (l : Leaf) (ps : Pages) : Prop where
  positive : l.span.start < l.span.stop
  inside : l.span.stop ≤ src.length
  chain : Chain side src l l.span.start ps
  cap : ps.length ≤ l.framing.maxPages

end Silmaril.Formats.Parquet.MapPage.V2Plain
