module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Index
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms

/-! Typed fields at the original Compact offsets, including the root's
explicit code, the group file offset and the full creator string. -/

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Footer.Wire.Compatible (SchemaFields MetadataWire)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples (chunk)
open FlatColumn.Expanded.OrderedInt32.Examples (chunkSpans)

private theorem slice : reader.source.toList = footer := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire reader (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide)⟩

private theorem rootFields : SchemaFields (fun _ => .int64) reader rootSpans root :=
  .requiredRoot rfl rfl rfl
    (atSpan 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text (by decide +kernel) rfl (by decide)))
    (atSpan 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields (fun _ => .int64) reader leafSpans
    ⟨some .int64, none, some .optional, "n", none⟩ :=
  .strict (.leaf true (atSpan 18 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide))) rfl
    (atSpan 20 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 22 [1, 110] rfl rfl (text (by decide +kernel) rfl (by decide))) rfl)

private theorem codes : ItemsWire (IntWire reader .i32) [6, 10] [3, 5] := by
  unfold IntWire
  exact V2Int64.Fixture.codes

private theorem columnFields : FlatColumnFields (fun _ => .int64) reader columnSpans chunk.metadata := by
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 10] [3, 5] :=
    ⟨[37], [6, 10], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 110] ["n"] :=
    ⟨[24], [1, 110], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 110]) (text (s := "n") (by decide +kernel) rfl (by decide)) .nil, by decide⟩
  refine ⟨rfl, atSpan 35 [4] rfl rfl ?_, atSpan 37 [37, 6, 10] rfl rfl codeList,
    atSpan 41 [24, 1, 110] rfl rfl path, atSpan 45 [0] rfl rfl ?_, atSpan 47 [12] rfl rfl ?_,
    atSpan 49 [96] rfl rfl ?_, atSpan 51 [96] rfl rfl ?_, atSpan 53 [8] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields : FlatChunkFields (fun _ => .int64) reader (chunkSpans 31 72) chunk := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan 32 [0] rfl rfl ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨34, columnBytes, footer.drop 72, 31, columnSpans, rfl,
      by rw [slice]; rfl, rfl, columnIndex 29, by decide, columnFields⟩

private theorem groupFields : FlatGroupFields (fun _ => .int64) reader groupSpans rg := by
  refine ⟨?_, atSpan 74 [96] rfl rfl ?_, atSpan 76 [12] rfl rfl ?_, atSpan 78 [8] rfl rfl ?_,
    atSpan 80 [96] rfl rfl ?_⟩
  · exact ⟨30, 73, rfl, [28], _, footer.drop 73, _, .short rfl rfl (by decide),
      by decide, chunksIndex 28, .cons chunkFields .nil, by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload : Footer.fileBytes source 52 174 = Bytes.ofList footer := by decide +kernel

public theorem root_read : readSchemaElement ⟨Footer.fileBytes source 52 174, {}, .canonical⟩ 4 =
    .ok (root, 17) := by
  rw [payload]
  exact Footer.Wire.Compatible.element (reader := reader) (suffix := footer.drop 17)
    rfl (rootIndex 31) (by decide) (by rw [slice]; rfl) rootFields

set_option maxRecDepth 4096 in
public theorem fileWire : MetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes source 52 174, {}, .canonical⟩ 0 122 metadata := by
  rw [payload]
  change MetadataWire (fun _ => .int64) reader 0 122 metadata
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 26 [12] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 25, rfl, [44], _, footer.drop 25, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨28, 82, rfl, [28], _, footer.drop 82, _, .short rfl rfl (by decide), by decide, groupsIndex 26,
      .cons groupFields .nil, by rw [slice]; rfl, rfl⟩
  · exact atSpan 83 (32 :: creatorBytes) rfl rfl (text (by decide +kernel) rfl (by decide))

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Fixture
