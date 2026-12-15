module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.Date.Leaf.Dictionary.Snappy.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Page
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Column

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy

open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

variable {l : Limits} {s : Bytes} {d : Dictionary} {layout : FlatPage.Layout} {b : Data}

/-- The existing signed INT32 entry reader expands the entire dictionary.
It needs only the physical frame and bounds, with no DATE binding. -/
theorem readEntries_wire (w : Entries l s d) (extent : Page.Checksum.PayloadWithin s d.frame) :
    Date.Leaf.Dictionary.Snappy.readEntries { toLimits := l } s d.frame = .ok d.entries.toList :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.entries w extent

/-- The stored slice satisfies the shared independent page-body relation. -/
theorem body_wire (w : b.Wire l s layout d.entries) :
    PageBody.Holds 1 b.sizes (b.page layout).params.version (body s b.frame).toList
      (.v2 b.definitions.toList b.expanded) ∧ PageBody.Fits l.scalar b.sizes :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.holds w

/-- Preparation preserves the raw validity mask and expands only the
flag-selected value suffix. An absent V2 flag is parsed as true. -/
theorem prepare_wire (w : b.Wire l s layout d.entries) :
    ScalarPage.prepareFor b.tag (b.page layout).params l.scalar (body s b.frame) =
      .ok ⟨b.slots.map Option.isSome, .ofList b.expanded⟩ :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.prepare w

/-- The original data parameters with the column codec retain their
encoding, counts and compression flag. Both encodings use the same mask. -/
theorem decodePage_wire (w : b.Wire l s layout d.entries) :
    (Internal.dataParameters layout b.frame.value).map (fun p => { p with codec := 1 }) =
      .ok (b.page layout).params ∧
    Internal.decodePage l s (some d) (b.page layout) = .ok b.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.page w

variable {footerStart rows : Nat} {field : FlatScan.Field} {m : Footer.ColumnMetadata}
  {span : Footer.Span} {bs : List Data}

/-- Both declared offsets and the complete frame sequence are recovered
from the original, compressed chunk span. -/
theorem ColumnWire.framed (w : ColumnWire l s footerStart field rows m span d bs) :
    Page.columnSpan footerStart m = some span ∧
    Page.readChunk l.page s span = .ok (d.frame :: bs.map Data.frame) ∧
    m.dictionaryPageOffset = some (d.frame.header.start : Int) ∧
    bs.head?.map (fun b => (b.frame.header.start : Int)) = some m.dataPageOffset :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.frames w

/-- After reading the leading dictionary, selecting the footer codec
on each original data header gives exactly these ordered nullable slots.
This is a composition of page primitives. The flat scanner refuses codec 1. -/
theorem ColumnWire.slots (w : ColumnWire l s footerStart field rows m span d bs) :
    Date.Leaf.Dictionary.Snappy.readEntries { toLimits := l } s d.frame = .ok d.entries.toList ∧
    ((bs.map Data.frame).mapM fun f => (Internal.dataParameters field.layout f.value).map
      (fun p => DataPage.mk f { p with codec := m.codec })) = .ok (bs.map (Data.page field.layout)) ∧
    ((bs.map (Data.page field.layout)).mapM (Internal.decodePage l s (some d))).map List.flatten =
      .ok (bs.flatMap Data.slots) ∧
    (bs.flatMap Data.slots).length = rows ∧
    (field.layout = .required → (bs.flatMap Data.slots).any Option.isNone = false) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.slots w

/-- At fixed limits and source position the dictionary, original frames
and ordered slots are independent of auxiliary wire witnesses. -/
theorem ColumnWire.unique {pos : Footer.Span} {e : Dictionary} {cs : List Data}
    (w : ColumnWire l s footerStart field rows m span d bs)
    (v : ColumnWire l s footerStart field rows m pos e cs) :
    span = pos ∧ d = e ∧ bs.map Data.frame = cs.map Data.frame ∧
      bs.flatMap Data.slots = cs.flatMap Data.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.unique w v

/-- Count each header and raw definition section once in each total.
Expanded IDs count encoded bytes, irrespective of the words they select. -/
theorem ColumnWire.sizes (w : ColumnWire l s footerStart field rows m span d bs) :
    let fs := d.frame :: bs.map Data.frame
    storedChunkBytes fs = storedBytes s d bs ∧ rawChunkBytes fs = expandedBytes d bs ∧
      m.totalCompressedSize = (storedBytes s d bs : Int) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.sizes w

/-- Used tags and the expanded declaration match the original frames
exactly when the additional independent declaration checks hold. -/
theorem ColumnWire.declared_iff (w : ColumnWire l s footerStart field rows m span d bs) :
    Declared m d bs ↔ Accounted m (d.frame :: bs.map Data.frame) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.declared_iff w

/-- Both existing flat column entry points refuse this codec before
reading the dictionary. Neither retries with another interpretation. -/
theorem ColumnWire.refused {limits : Snapshot.FlatInt32Dictionary.Limits} {c : Footer.ColumnChunk}
    (w : ColumnWire l s footerStart field rows c.metadata span d bs) :
    DictionaryChunk.scanColumn l s footerStart field rows c.metadata = .error .columnCodec ∧
    Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows c = .error (.codec 1) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.refused w

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy
