module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.Defs

/-! Optional V2 and chunk-size checks for the existing Snappy PLAIN
scanner. No source or other scanner dispatches here. -/

namespace Silmaril.Formats.Parquet.FlatScan.Snappy.V2

public inductive Error where
  | scan (reason : ColumnFailure AdapterError)
  | storedLimit | expandedLimit | expandedSize | declarations
  deriving DecidableEq, Repr

private def covers (levels : Bool) (f : Page.Frame) : Bool :=
  match f.value.kind with
  | .dataV2 i => i.encoding == 0 && (i.repetitionBytes + i.definitionBytes == 0 || levels)
  | _ => false

private def expandedSize (frames : List Page.Frame) : Nat :=
  (frames.map fun f => f.header.stop - f.header.start + f.value.uncompressedSize).sum

/-- Compare the signed footer totals to header-inclusive caps before
framing. Check the expanded sum and used tags before any payload decode.
The existing scanner frames the same immutable interval again and owns
all page decoding, row, CRC and encoding-list checks. -/
public def scanColumn (l : Limits) (pages : ScalarPage.Limits) (maxStored maxExpanded : Nat)
    (s : Bytes) (footerStart : Nat) (field : Field) (rows : Nat) (c : Footer.ColumnChunk) :
    Except Error (ColumnValues rows) :=
  let m := c.metadata
  if rows > l.maxRows then .error (.scan (.column .rowLimit))
  else if m.codec ≠ 1 then .error (.scan (.column (.columnCodec field.name)))
  else if m.dictionaryPageOffset.isSome || m.indexPageOffset.isSome then .error (.scan (.column .unsupportedKind))
  else if (maxStored : Int) < m.totalCompressedSize then .error .storedLimit
  else if m.totalUncompressedSize < 0 then .error .expandedSize
  else if (maxExpanded : Int) < m.totalUncompressedSize then .error .expandedLimit
  else match Page.columnSpan footerStart m with
    | none => .error (.scan (.column (.columnBounds field.name)))
    | some pos =>
      match Page.readChunk l.page s pos with
      | .error reason => .error (.scan (.column (.page reason)))
      | .ok fs =>
        if m.totalUncompressedSize ≠ (expandedSize fs : Int) then .error .expandedSize
        else if 0 ∉ m.encodings ∨ fs.all (covers (decide (3 ∈ m.encodings))) = false then .error .declarations
        else (scanColumnSnappy l (decodePage pages) s footerStart field rows c).mapError .scan

end Silmaril.Formats.Parquet.FlatScan.Snappy.V2
