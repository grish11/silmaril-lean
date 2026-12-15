module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.ToIpc.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs

/-! A separately imported, bounded source for dictionary-backed raw Snappy
INT32. The schema and all group and column positions come from one snapshot. -/

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy

open DictionaryChunk.V2.Snappy.Scanner (Budget)

@[expose] public section

inductive Error where
  | source (reason : FlatInt32Dictionary.Error)
  | column (index : Nat) (name : String) (reason : DictionaryChunk.V2.Snappy.Scanner.Error)
  deriving DecidableEq, Repr

end

private def readField (l : Limits) (cap : Budget) (s : Bytes) (start rows : Nat)
    (item : (FlatScan.Field × Footer.ColumnChunk) × Nat) :
    Except Error (FlatScan.Field × FlatScan.ColumnValues rows) := do
  let ((field, chunk), i) := item
  let slots ← (DictionaryChunk.V2.Snappy.Scanner.scanColumn l.dictionary cap s start field rows
    chunk.metadata).mapError (.column i field.name)
  let cells := slots.toArray
  if sized : cells.size = rows then .ok (field, ⟨cells, sized⟩)
  else .error (.column i field.name (.column .rowCount))

/-- Assemble all physical columns in footer order. Each call to the scanner
starts with a fresh dictionary. No partial group is published. -/
public def decodeGroup (l : Limits) (cap : Budget) (fs : List FlatScan.Field) :
    DecodeGroup (ToIpc.schema fs) FlatInt32.Cell Error := fun sn _ g => do
  let n := g.numRows.toNat
  if g.numRows < 0 ∨ l.plain.groups.maxRows < n then throw (.source .groupRowLimit)
  if l.plain.groups.maxCells < n * fs.length then throw (.source .groupCellLimit)
  if fs.length ≠ g.columns.length then throw (.source (.columnArity fs.length g.columns.length))
  let cols ← (fs.zip g.columns).zipIdx.mapM (readField l cap sn.bytes sn.footer.start n)
  ((FlatScan.Batch.mk n cols).rows.mapM (Internal.typedRow (ToIpc.schema fs))).mapError .source

/-- Derive the ordered schema from the checked footer. Reuse the existing
flat schema and snapshot policies. Column codecs are checked on read. -/
public def openFile (l : Limits) (bytes : Bytes) :
    Except (Snapshot.Error Error) (Checked × List FlatScan.Field) := do
  if l.maxFileBytes < bytes.length then throw (.input (.source .fileByteLimit))
  let sn ← Snapshot.check l.plain.snapshot bytes
  let fs ← (FlatScan.flatSchema l.plain.groups sn.metadata.schema).mapError
    fun e => .schema (.source (.schema e))
  if l.maxGroups < sn.metadata.rowGroups.length then throw (.schema (.source .groupLimit))
  if sn.metadata.numRows < 0 ∨ l.maxFileRows < sn.metadata.numRows.toNat then
    throw (.schema (.source .fileRowLimit))
  if l.maxFileCells < sn.metadata.numRows.toNat * fs.length then throw (.schema (.source .fileCellLimit))
  return (sn, fs)

/-- Pull complete groups in footer order without codec fallback. The budgets
apply per chunk. Group byte totals and cross-chunk separation are independent. -/
public def readAll (l : Limits) (cap : Budget) (bytes : Bytes) :
    Arrow.Events.EventStream String FlatInt32.Cell (Snapshot.Error Error) :=
  match openFile l bytes with
  | .error reason => .error reason
  | .ok (sn, fs) => sn.readAll (decodeGroup l cap fs)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy
