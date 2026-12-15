module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Layout
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Read

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner

open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

variable {l : Limits} {cap : Budget} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Data}

/-- Independent frame, dictionary and value evidence, declarations and
header-inclusive caps suffice for exact ordered column readback. -/
theorem scanColumn_wire (w : ColumnWire l s start field rows m span d bs)
    (decl : Declared m d bs) (stored : storedBytes s d bs ≤ cap.stored)
    (expanded : expandedBytes d bs ≤ cap.expanded) :
    scanColumn l cap s start field rows m = .ok (bs.flatMap Data.slots) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.complete w decl stored expanded

/-- Every successful scan checks the two offsets, encoding inclusion,
chunk sizes and budgets on the original frames. This statement concerns
one local interval and imposes no restriction on other chunks. -/
theorem scanColumn_accounted {xs : List (Option Int32)}
    (h : scanColumn l cap s start field rows m = .ok xs) :
    xs.length = rows ∧ rows ≤ l.maxRows ∧ (field.layout = .required → xs.any Option.isNone = false) ∧
    ∃ pos first rest, Page.columnSpan start m = some pos ∧
      4 ≤ pos.start ∧ pos.start < pos.stop ∧ pos.stop ≤ start ∧ pos.stop ≤ s.length ∧
      Page.readChunk l.page s pos = .ok (first :: rest) ∧
      m.dictionaryPageOffset = some (first.header.start : Int) ∧
      rest.head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset ∧
      Accounted m (first :: rest) ∧
      storedChunkBytes (first :: rest) ≤ cap.stored ∧ rawChunkBytes (first :: rest) ≤ cap.expanded :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.accounted h

/-- On independently witnessed bytes, the remaining declaration and
chunk budget checks characterize success and determine all slots. -/
theorem scanColumn_ok_iff {xs : List (Option Int32)} (w : ColumnWire l s start field rows m span d bs) :
    scanColumn l cap s start field rows m = .ok xs ↔
      Declared m d bs ∧ storedBytes s d bs ≤ cap.stored ∧ expandedBytes d bs ≤ cap.expanded ∧
        xs = bs.flatMap Data.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.ok_iff w

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner
