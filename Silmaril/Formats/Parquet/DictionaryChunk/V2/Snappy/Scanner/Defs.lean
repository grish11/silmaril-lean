module

public import Silmaril.Formats.Parquet.Date.Leaf.Dictionary.Snappy.Defs

/-! A separately selected physical INT32 column reader. No snapshot or
default scanner dispatches here. Only the signed dictionary-word reader
is shared with DATE. -/

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner

@[expose] public section

/-- Both chunk budgets include all original page headers. -/
structure Budget where
  stored : Nat
  expanded : Nat

inductive Error where
  | column (cause : DictionaryChunk.Error)
  | dictionary (cause : Date.Leaf.Dictionary.Snappy.PageError)
  | storedLimit | expandedLimit | expandedSize
  | missingEncoding (tag : Int)
  | data (offset : Nat) (cause : DictionaryChunk.Error)
  deriving DecidableEq, Repr

end

private def locate (l : Limits) (cap : Budget) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (m : Footer.ColumnMetadata) : Except Error Footer.Span :=
  if m.pathInSchema ≠ [field.name] then .error (.column .columnPath)
  else if m.physicalType ≠ .int32 then .error (.column .columnType)
  else if m.codec ≠ 1 then .error (.column .columnCodec)
  else if m.numValues ≠ (rows : Int) then .error (.column .rowCount)
  else if l.maxRows < rows then .error (.column .rowLimit)
  else if m.indexPageOffset.isSome then .error (.column .skippedPage)
  else if m.dictionaryPageOffset.isNone then .error (.column .missingDictionary)
  else if (cap.stored : Int) < m.totalCompressedSize then .error .storedLimit
  else if m.totalUncompressedSize < 0 then .error .expandedSize
  else if (cap.expanded : Int) < m.totalUncompressedSize then .error .expandedLimit
  else match Page.columnSpan footerStart m with
    | none => .error (.column .columnBounds)
    | some span => .ok span

private def plan (l : Limits) (layout : FlatPage.Layout) (ids levels : Bool)
    (f : Page.Frame) : Except Error DataPage :=
  let fail := Error.data f.header.start
  match f.value.kind with
  | .dataV2 info =>
    if f.value.crc.isSome then .error (fail .crcUnsupported)
    else if l.scalar.compressedBytes < f.value.compressedSize ∨
        l.scalar.uncompressedBytes < f.value.uncompressedSize then .error (fail .pageByteLimit)
    else if info.encoding ≠ 0 ∧ info.encoding ≠ 8 then .error (fail .pageEncoding)
    else if info.encoding = 8 ∧ ids = false then .error (.missingEncoding 8)
    else if 0 < info.repetitionBytes + info.definitionBytes ∧ levels = false then .error (.missingEncoding 3)
    else ((Internal.dataParameters layout f.value).map
      (fun p => DataPage.mk f { p with codec := 1 })).mapError fail
  | .dictionary _ => .error (fail .misplacedDictionary)
  | _ => .error (fail .skippedPage)

-- Sum original header extents and advertised expanded bodies in Nat.
-- The payload decoders subsequently enforce each advertised output length.
private def expandedSize (frames : List Page.Frame) : Nat :=
  (frames.map fun f => f.header.stop - f.header.start + f.value.uncompressedSize).sum

private def scanFrames (l : Limits) (s : Bytes) (layout : FlatPage.Layout) (rows : Nat)
    (m : Footer.ColumnMetadata) (first : Page.Frame) (rest : List Page.Frame) :
    Except Error (List (Option Int32)) :=
  if m.dictionaryPageOffset ≠ some (first.header.start : Int) then .error (.column .dictionaryOffset)
  else if rest.head?.map (fun f => (f.header.start : Int)) ≠ some m.dataPageOffset then .error (.column .dataOffset)
  else if m.totalUncompressedSize ≠ (expandedSize (first :: rest) : Int) then .error .expandedSize
  else if first.value.crc.isSome then .error (.column .crcUnsupported)
  else if 0 ∉ m.encodings then .error (.missingEncoding 0)
  else do
    let data ← rest.mapM (plan l layout (decide (8 ∈ m.encodings)) (decide (3 ∈ m.encodings)))
    if (data.map (·.params.numValues)).sum ≠ rows then throw (.column .rowCount)
    let entries ← (Date.Leaf.Dictionary.Snappy.readEntries { toLimits := l } s first).mapError .dictionary
    let d : Dictionary := ⟨first, entries.toArray⟩
    let pages ← data.mapM fun p => (Internal.decodePage l s (some d) p).mapError (.data p.frame.header.start)
    let slots := pages.flatten
    if slots.length ≠ rows then .error (.column .rowCount)
    else if layout = .required ∧ slots.any Option.isNone then .error (.column .requiredNull)
    else .ok slots

/-- Opt-in, CRC-free codec-1 INT32 with one leading PLAIN dictionary and
V2 RLE_DICTIONARY or PLAIN data. All offsets are absolute. The original
frame tag selects the decoder and its flag selects the value codec.
The caller supplies the footer start and metadata. The scanner checks
one local interval, used tags and both sizes. It returns no partial
slots and never retries a failed interpretation. -/
public def scanColumn (l : Limits) (cap : Budget) (s : Bytes) (footerStart : Nat)
    (field : FlatScan.Field) (rows : Nat) (m : Footer.ColumnMetadata) :
    Except Error (List (Option Int32)) := do
  let span ← locate l cap footerStart field rows m
  let fs ← (Page.readChunk l.page s span).mapError (.column ∘ .page)
  match fs with
  | [] => .error (.column .missingDictionary)
  | first :: rest => scanFrames l s field.layout rows m first rest

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner
