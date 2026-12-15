module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs

/-! Opt-in dispatch on each original INT32 column's codec and dictionary
offset. Reuse the flat snapshot opener and both bounded readers. -/

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec

open DictionaryChunk.V2.Snappy.Scanner (Budget)

/-- Codec 0 delegates to the existing offset-based reader. Codec 1 requires
a leading dictionary. A failure never selects another reader. -/
public def readColumn (l : Limits) (cap : Budget) (s : Bytes) (start rows i : Nat)
    (field : FlatScan.Field) (c : Footer.ColumnChunk) :
    Except Snappy.Error (FlatScan.ColumnValues rows) :=
  let m := c.metadata
  let fail := fun reason => Snappy.Error.source (.column i field.name reason)
  if m.codec = 0 then (Internal.readColumn l s start field rows c).mapError fail
  else if m.codec ≠ 1 then .error (fail (.codec m.codec))
  else if m.dictionaryPageOffset.isNone then .error (.column i field.name (.column .missingDictionary))
  else do
    let slots ← (DictionaryChunk.V2.Snappy.Scanner.scanColumn l.dictionary cap s start field rows
      m).mapError (.column i field.name)
    let cells := slots.toArray
    if sized : cells.size = rows then .ok ⟨cells, sized⟩
    else .error (.column i field.name (.column .rowCount))

private def readField (l : Limits) (cap : Budget) (s : Bytes) (start rows : Nat)
    (item : (FlatScan.Field × Footer.ColumnChunk) × Nat) :
    Except Snappy.Error (FlatScan.Field × FlatScan.ColumnValues rows) :=
  let ((field, chunk), i) := item
  (readColumn l cap s start rows i field chunk).map (field, ·)

/-- All original columns must succeed before a group can be published. -/
public def decodeGroup (l : Limits) (cap : Budget) (fs : List FlatScan.Field) :
    DecodeGroup (ToIpc.schema fs) FlatInt32.Cell Snappy.Error := fun sn _ g => do
  let n := g.numRows.toNat
  if g.numRows < 0 ∨ l.plain.groups.maxRows < n then throw (.source .groupRowLimit)
  if l.plain.groups.maxCells < n * fs.length then throw (.source .groupCellLimit)
  if fs.length ≠ g.columns.length then throw (.source (.columnArity fs.length g.columns.length))
  let cols ← (fs.zip g.columns).zipIdx.mapM (readField l cap sn.bytes sn.footer.start n)
  ((FlatScan.Batch.mk n cols).rows.mapM (Internal.typedRow (ToIpc.schema fs))).mapError .source

/-- Open once and pull in footer order. The two additional byte caps apply
only to Snappy chunks. Codec 0 retains its existing limits and policy. -/
public def readAll (l : Limits) (cap : Budget) (bytes : Bytes) :
    Arrow.Events.EventStream String FlatInt32.Cell (Snapshot.Error Snappy.Error) :=
  match Snappy.openFile l bytes with
  | .error reason => .error reason
  | .ok (sn, fs) => sn.readAll (decodeGroup l cap fs)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec
