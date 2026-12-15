module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Read
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Validate
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Binding

public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed

open ThriftCompact ThriftCompact.Wire Traversal
open ByteStreamSplitPage.V2Fixed (Leaf)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {reader : Reader} {bytes suffix : List UInt8} {offset : Nat} {spans : List Field}

/-- Read a root or a fixed leaf with its signed width and repetition intact. -/
theorem readSchemaElement_wire {depth : Nat} {element : Footer.SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : SchemaFields reader spans element) :
    readSchemaElement reader offset = .ok (element, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.readSchemaElement_wire nesting index count at_ fields

/-- Recover the physical type, path, codec, encodings, counts, offsets and sizes. -/
theorem readColumnMetadata_wire {depth : Nat} {m : Footer.ColumnMetadata}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : ColumnFields reader spans m) :
    readColumnMetadata reader offset = .ok (m, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.readColumnMetadata_wire nesting index count at_ fields

/-- Consume the original plaintext metadata exactly through its Compact STOP. -/
theorem readMetadataPrefix_wire {r : Root} {stop : Nat} {m : Footer.Metadata}
    (wire : MetadataWire r reader offset stop m) :
    Footer.readMetadataPrefix reader offset = .ok (m, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.readMetadataPrefix_wire wire

/-- The strict grammar requires omission on the original root. The
compatibility grammar also permits an explicitly REQUIRED root. -/
theorem MetadataWire.strict_iff {stop : Nat} {m : Metadata}
    (w : MetadataWire .compatible reader offset stop m) :
    MetadataWire .strict reader offset stop m ↔ m.schema.head?.bind (·.repetition) = none :=
  ⟨fun strict => strict.1 rfl, fun omitted => ⟨fun _ => omitted, w.2⟩⟩

theorem MetadataWire.compatible {stop : Nat} {m : Metadata}
    (w : MetadataWire .strict reader offset stop m) : MetadataWire .compatible reader offset stop m :=
  ⟨by simp, w.2⟩

/-- Independent flat schema, counts and per-column intervals suffice for validation. -/
theorem validate_fixed {start depth : Nat} {metadata : Metadata} (valid : Valid start depth metadata) :
    validate start depth metadata = .ok () :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.validate_fixed valid

variable {l : Snapshot.Limits} {r : Root} (f : Source l r)

/-- Exact native opening on the original bytes, for either root grammar. -/
theorem Source.footer_read :
    readFooter l.footer f.bytes = .ok (f.footer, f.metadata) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.footer_read f

/-- Each original leaf supplies its own layout and positive checked width. -/
theorem Source.leaf_at {i : Nat} {e : SchemaElement} (loc : f.metadata.schema.tail[i]? = some e) :
    ∃ layout width, Leaf e layout width :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.leaf_at f loc

/-- Open the snapshot and bind each original ordinal. Name, type and repetition
are checked by the binder. The retained leaf supplies the width to the selector. -/
theorem Source.open_bind {Failure : Type*} :
    ∃ s, Snapshot.check (Failure := Failure) l f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      s.groupCount = f.metadata.rowGroups.length ∧ (∀ j, s.groupAt j = f.metadata.rowGroups[j]?) ∧
      ∀ (i : Nat) e layout width, f.metadata.schema.tail[i]? = some e → Leaf e layout width →
        ∃ b, FlatColumn.bindColumn s ⟨e.name, .fixedLenByteArray, layout⟩ = .ok b ∧
          b.columnOrdinal = i ∧ b.leaf = e ∧ b.leaf.typeLength = some (width : Int) ∧
          ByteStreamSplitPage.selectKind b.leaf .fixedLenByteArray = .ok (.fixedLenBytes width) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.open_bind f

/-- Match the physical type, path and local bounds at the original group and leaf. -/
theorem Source.column_at {j i : Nat} {g : RowGroup} {e : SchemaElement}
    (group : f.metadata.rowGroups[j]? = some g) (leaf : f.metadata.schema.tail[i]? = some e) :
    ∃ c, g.columns[i]? = some c ∧ c.metadata.pathInSchema = [e.name] ∧
      c.metadata.physicalType = .fixedLenByteArray ∧ ColumnBounds f.footer.start c :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.column_at f group leaf

/-- Given the separate tag-9 declarations, the data offset begins the exact
positive stored interval. No page or cross-column layout fact follows. -/
theorem Split.span {g : RowGroup} {c : ColumnChunk} {start : Nat}
    (h : Split g c.metadata) (bounds : ColumnBounds start c) :
    DataInterval start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Page.columnSpan start c.metadata = some (dataSpan c.metadata) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.split_span h bounds

/-- Pair the original leaf width with this group's tag-9 column declarations
and stored span. The tag and count conditions are additional hypotheses. -/
theorem Source.split_at {j i : Nat} {g : RowGroup} {e : SchemaElement}
    (group : f.metadata.rowGroups[j]? = some g) (leaf : f.metadata.schema.tail[i]? = some e)
    (tags : ∀ c ∈ g.columns, Split g c.metadata) :
    ∃ layout width c, Leaf e layout width ∧ g.columns[i]? = some c ∧
      c.metadata.pathInSchema = [e.name] ∧ c.metadata.physicalType = .fixedLenByteArray ∧
      Split g c.metadata ∧ ColumnBounds f.footer.start c ∧
      Page.columnSpan f.footer.start c.metadata = some (dataSpan c.metadata) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.split_at f group leaf tags

/-- Across either root grammar, the same original bytes fix the leaf, repetition
and width at this ordinal. A distinct neighbor width cannot be substituted. -/
theorem Source.same_position {r' : Root} (other : Source l r') (same : f.bytes = other.bytes)
    {i : Nat} {e e' : SchemaElement} {layout layout' : FlatColumn.Layout} {w w' : Nat}
    (here : f.metadata.schema.tail[i]? = some e) (there : other.metadata.schema.tail[i]? = some e')
    (a : Leaf e layout w) (b : Leaf e' layout' w') :
    e = e' ∧ layout = layout' ∧ w = w' :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.same_position f other same here there a b

/-- Schema element zero is the root. Comparing the width at ordinal i + 1
accepts exactly the witnessed width, including on files without pages. -/
theorem width_at {schema : List SchemaElement} {i : Nat} {e : SchemaElement}
    {layout : FlatColumn.Layout} {w : Nat} (loc : schema.tail[i]? = some e) (h : Leaf e layout w) (n : Nat) :
    (schema[i + 1]?).bind (·.typeLength) = some (n : Int) ↔ n = w := by
  rw [← List.getElem?_tail, loc]
  simp [h.declared, eq_comm]
  omega

end Silmaril.Formats.Parquet.Footer.Wire.Fixed
