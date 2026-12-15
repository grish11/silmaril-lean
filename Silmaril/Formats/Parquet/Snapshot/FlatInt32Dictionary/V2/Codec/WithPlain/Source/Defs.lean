module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Source.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Checked.Defs

/-! Opt in to bounded dictionary-free Snappy alongside the three existing
INT32 branches. There is no retry after a decoder error. -/

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open DictionaryChunk.V2.Snappy.Scanner (Budget)

public inductive Error where
  | prior (reason : Snappy.Error)
  | plain (index : Nat) (name : String) (reason : FlatScan.Snappy.V2.Error)
  deriving DecidableEq, Repr

private def liftError : Snapshot.Error Snappy.Error → Snapshot.Error Error
  | .input e => .input (.prior e)
  | .schema e => .schema (.prior e)
  | .decode i e => .decode i (.prior e)
  | .footer e => .footer e
  | .invalidMetadata e => .invalidMetadata e
  | .groupIndex i => .groupIndex i
  | .rowCount i expected actual => .rowCount i expected actual

/-- Both Snappy branches have the same header-inclusive chunk caps.
The dictionary offset selects the page and scalar limits. -/
public def readColumn (l : Limits) (cap : Budget) (s : Bytes) (footerStart rows i : Nat)
    (field : FlatScan.Field) (c : Footer.ColumnChunk) :
    Except Error (FlatScan.ColumnValues rows) :=
  if c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none then
    (FlatScan.Snappy.V2.scanColumn l.plain.groups l.plain.pages cap.stored cap.expanded
      s footerStart field rows c).mapError (.plain i field.name)
  else (Codec.readColumn l cap s footerStart rows i field c).mapError .prior

private def readField (l : Limits) (cap : Budget) (s : Bytes) (footerStart rows : Nat)
    (item : (FlatScan.Field × Footer.ColumnChunk) × Nat) :
    Except Error (FlatScan.Field × FlatScan.ColumnValues rows) :=
  let ((field, chunk), i) := item
  (readColumn l cap s footerStart rows i field chunk).map (field, ·)

/-- Materialize one whole group in original leaf order. -/
public def decodeGroup (l : Limits) (cap : Budget) (fs : List FlatScan.Field) :
    DecodeGroup (ToIpc.schema fs) FlatInt32.Cell Error := fun sn _ g => do
  let n := g.numRows.toNat
  if g.numRows < 0 ∨ l.plain.groups.maxRows < n then throw (.prior (.source .groupRowLimit))
  if l.plain.groups.maxCells < n * fs.length then throw (.prior (.source .groupCellLimit))
  if fs.length ≠ g.columns.length then throw (.prior (.source (.columnArity fs.length g.columns.length)))
  let cols ← (fs.zip g.columns).zipIdx.mapM (readField l cap sn.bytes sn.footer.start n)
  ((FlatScan.Batch.mk n cols).rows.mapM (Internal.typedRow (ToIpc.schema fs))).mapError
    (fun e => .prior (.source e))

/-- Reuse the original snapshot opener and indexed event traversal. -/
public def readAll (l : Limits) (cap : Budget) (bytes : Bytes) :
    Arrow.Events.EventStream String FlatInt32.Cell (Snapshot.Error Error) :=
  match Snappy.openFile l bytes with
  | .error reason => .error (liftError reason)
  | .ok (sn, fs) => sn.readAll (decodeGroup l cap fs)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
