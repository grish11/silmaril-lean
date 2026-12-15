module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs

/-! Compatibility with writers that serialize REQUIRED on the root.
The normative flat footer grammar remains unchanged. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Compatible

open ThriftCompact ThriftCompact.Wire Traversal

/-- The only new shape is a group root with exactly the three witnessed
fields. The stored repetition code must be zero and remains in the record. -/
inductive SchemaFields (types : List String → FlatType) (reader : Reader) (spans : List Field) :
    SchemaElement → Prop where
  | strict {e} (fields : FlatSchemaFields types reader spans e) : SchemaFields types reader spans e
  | requiredRoot {name : String} {children : Int} (count : spans.length = 3)
      (noType : spans.filter (·.id == 1) = []) (noLength : spans.filter (·.id == 2) = [])
      (rep : FieldAt reader spans 3 .i32 (IntWire reader .i32) 0)
      (text : FieldAt reader spans 4 .binary (TextWire reader) name)
      (arity : FieldAt reader spans 5 .i32 (IntWire reader .i32) children) :
      SchemaFields types reader spans ⟨none, none, some .required, name, some children⟩

/-- The schema element rule is the sole difference from FlatFileFields. -/
structure FileFields (types : List String → FlatType) (reader : Reader) (spans : List Field)
    (m : Metadata) : Prop where
  plaintext : ∀ f ∈ spans, f.id ≠ 8 ∧ f.id ≠ 9
  version : FieldAt reader spans 1 .i32 (IntWire reader .i32) m.version
  schema : ∃ start stop, spans.filter (·.id == 2) = [⟨2, .payload .list, start, stop⟩] ∧
    StructListWire reader (SchemaFields types reader) start stop m.schema
  numRows : FieldAt reader spans 3 .i64 (IntWire reader .i64) m.numRows
  rowGroups : ∃ start stop, spans.filter (·.id == 4) = [⟨4, .payload .list, start, stop⟩] ∧
    StructListWire reader (FlatGroupFields types reader) start stop m.rowGroups
  createdBy : OptionalFieldAt reader spans 6 .binary (TextWire reader) m.createdBy

/-- Independent evidence for one headerless FileMetaData struct through
STOP. Bytes after `stop` may remain in the source. Semantic validation
of the declared schema, counts and extents is separate. -/
def MetadataWire (types : List String → FlatType) (reader : Reader) (start stop : Nat) (m : Metadata) : Prop :=
  ∃ depth bytes suffix spans,
    reader.limits.maxDepth = depth + 1 ∧
    IndexedFieldsWire reader.mode reader.limits depth 0 start bytes spans ∧
    spans.length ≤ reader.limits.maxStructFields ∧
    reader.source.toList.drop start = bytes ++ suffix ∧ stop = start + bytes.length ∧
    FileFields types reader spans m

end Silmaril.Formats.Parquet.Footer.Wire.Compatible
