module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Footer
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs

/-! The original schema and column indices also witness the modified
footer. The typed payload spans refer to the new source slice. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples (columnBytes chunk)
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt chunkSpans)
open Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Fixture
  (columnSpans groupSpans fileSpans rootSpans leafSpans schemaIndex chunksIndex columnIndex)

private def reader : Traversal.Reader := ⟨.ofList footer, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 5) 22 groupBytes [groupSpans] := by
  refine .cons (bytes := groupBytes) ?_ (by decide) .nil
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by simp)) (chunksIndex d) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 48 22 96 1 (by decide)) <|
    .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) <| .field (shortInt 3 6 .i64 47 54 94 3 (by decide)) .stop

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 25) (by decide)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire reader [1, c] s := by
  unfold TextWire
  exact V2Int64.Fixture.text eq

private theorem sizeWire : IntWire reader .i64 [96] 48 := by
  unfold IntWire
  exact V2Int64.Fixture.sizeWire

private theorem codes : ItemsWire (IntWire reader .i32) [6, 10] [3, 5] := by
  unfold IntWire
  exact V2Int64.Fixture.codes

private theorem rootFields : FlatSchemaFields (fun _ => .int64) reader rootSpans ⟨none, none, none, "s", some 1⟩ :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : FlatSchemaFields (fun _ => .int64) reader leafSpans ⟨some .int64, none, some .optional, "n", none⟩ :=
  .leaf true (atSpan 11 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide))) rfl
    (atSpan 13 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 15 [1, 110] rfl rfl (text (by decide +kernel))) rfl

private theorem columnFields : FlatColumnFields (fun _ => .int64) reader columnSpans chunk.metadata := by
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 10] [3, 5] :=
    ⟨[37], [6, 10], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 110] ["n"] :=
    ⟨[24], [1, 110], rfl, .short rfl rfl (by decide), .cons (text (by decide +kernel)) .nil, by decide⟩
  refine ⟨rfl, atSpan 28 [4] rfl rfl ?_, atSpan 30 [37, 6, 10] rfl rfl codeList,
    atSpan 34 [24, 1, 110] rfl rfl path, atSpan 38 [0] rfl rfl ?_, atSpan 40 [12] rfl rfl ?_,
    atSpan 42 [96] rfl rfl sizeWire, atSpan 44 [96] rfl rfl sizeWire,
    atSpan 46 [8] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields : FlatChunkFields (fun _ => .int64) reader (chunkSpans 24 48) chunk := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan 25 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨27, columnBytes, footer.drop 48, 31, columnSpans, rfl,
      by rw [slice]; rfl, rfl, columnIndex 30, by decide, columnFields⟩

private theorem groupFields : FlatGroupFields (fun _ => .int64) reader groupSpans rg := by
  refine ⟨?_, atSpan 50 [96] rfl rfl sizeWire, atSpan 52 [12] rfl rfl ?_, rfl,
    atSpan 54 [94] rfl rfl (.int _ (.last 94 (by decide)) (by decide) (by decide))⟩
  · exact ⟨23, 49, rfl, [28], _, footer.drop 49, _, .short rfl rfl (by simp),
      by simp [reader], chunksIndex 29, .cons chunkFields .nil, by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)

public theorem fileWire : FlatMetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes source 52 109, {}, .canonical⟩ 0 57 metadata := by
  rw [show Footer.fileBytes source 52 109 = Bytes.ofList footer by decide +kernel]
  change FlatMetadataWire (fun _ => .int64) reader 0 57 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 19 [12] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 18, rfl, [44], _, footer.drop 18, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨21, 56, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide, groupsIndex 27,
      .cons groupFields .nil, by rw [slice]; rfl, rfl⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Fixture
