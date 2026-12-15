module

public import Silmaril.Formats.Parquet.ListPage.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
public import Silmaril.Formats.Parquet.Page.Checksum.Defs

/-! Page-local codec-0 V2 PLAIN for a nullable LIST of nullable INT32.
The caller selects the leaf. This module does not open or bind a footer. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListPage.V2Plain

def repetitions (es : List Event) := es.map (·.wire.1)
def definitions (es : List Event) := es.map (·.wire.2.1)
def present (es : List Event) := es.filterMap (·.wire.2.2)

/-- Independent level streams and the exact signed, little-endian PLAIN suffix. -/
structure Sections (l : Hybrid.Limits) (rep defn words : Bytes) (es : List Event) : Prop where
  count : es.length < Hybrid.runLimit
  slots : es.length ≤ l.values
  repCap : rep.length ≤ l.bytes
  defCap : defn.length ≤ l.bytes
  reps : Hybrid.Wire 1 es.length rep.toList (repetitions es)
  defs : Hybrid.Wire 2 es.length defn.toList (definitions es)
  plain : words = Plain.encodeInt32 (present es)

/-- Complete rows determine all slots, including nonphysical placeholders. -/
structure Body (l : Limits) (i : Page.DataV2) (body : Bytes) (rows : List Row) : Prop where
  rowCap : i.numRows ≤ l.maxRows
  rowCount : rows.length = i.numRows
  slotCount : (rows.flatMap rowEvents).length = i.numValues
  nullCount : (present (rows.flatMap rowEvents)).length + i.numNulls = i.numValues
  sections : ∃ rep defn words : Bytes, rep.length = i.repetitionBytes ∧ defn.length = i.definitionBytes ∧
    body.toList = rep.toList ++ defn.toList ++ words.toList ∧
    Sections l.levels rep defn words (rows.flatMap rowEvents)

inductive Failure where
  | framing (e : Page.Error)
  | checksum (e : Page.Checksum.Error)
  | page (e : ListPage.Error)
  | nullCount
  deriving DecidableEq, Repr

/-- Reconstruction starts with an empty state on every V2 page. -/
def assemble (i : Page.DataV2) (es : List Event) : Except Failure (List Row) := do
  let rows ← (reconstruct es).mapError .page
  if rows.length ≠ i.numRows then throw (.page (.rowCount i.numRows rows.length))
  if (present es).length + i.numNulls ≠ i.numValues then throw .nullCount
  return rows

def decode (l : Limits) (i : Page.DataV2) (body : Bytes) :
    Except Failure (List Event × List Row) := do
  if l.maxRows < i.numRows then throw (.page .rowLimit)
  if body.length < i.repetitionBytes + i.definitionBytes then throw (.page .bodySize)
  let bs := body.toList
  let rest := bs.drop i.repetitionBytes
  let es ← (decodeSections l i.numValues (.ofList (bs.take i.repetitionBytes))
    (.ofList (rest.take i.definitionBytes)) (.ofList (rest.drop i.definitionBytes))).mapError .page
  return (es, ← assemble i es)

structure Result where
  frame : Page.Frame
  checksum : Page.Checksum.Status
  events : List Event
  rows : List Row
  deriving DecidableEq, Repr

/-- Codec 0 uses identity for either resolved V2 flag. Verify the stored
body before decoding. The next cursor is the returned frame's payload stop. -/
def read (framing : Page.Limits) (l : Limits) (codec : Int) (source : Bytes)
    (chunk : Footer.Span) (cursor : Nat) : Except Failure Result := do
  if codec ≠ 0 then throw (.page (.codec codec))
  let f ← (Page.readPage framing source chunk cursor).mapError .framing
  let .dataV2 i := f.value.kind | throw (.page .pageKind)
  if i.encoding ≠ 0 then throw (.page .encoding)
  if f.value.uncompressedSize ≠ f.value.compressedSize then throw (.page .bodySize)
  let status ← (Page.Checksum.verify l.maxBodyBytes source f).mapError .checksum
  let (es, rows) ← decode l i (Page.Checksum.payloadBytes source f)
  return ⟨f, status, es, rows⟩

end Silmaril.Formats.Parquet.ListPage.V2Plain
