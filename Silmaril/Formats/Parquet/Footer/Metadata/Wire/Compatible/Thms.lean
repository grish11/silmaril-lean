module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Compatible

public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Compatible

open ThriftCompact ThriftCompact.Wire Traversal

variable {reader : Reader} {types : List String → Footer.FlatType} {bytes suffix : List UInt8}
  {offset stop : Nat} {spans : List Field} {m : Footer.Metadata}

/-- Every strict witness embeds over the same reader, cursors and record. -/
theorem ofStrict (w : FlatMetadataWire types reader offset stop m) :
    MetadataWire types reader offset stop m :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.ofStrict w

/-- The schema callback retains the original repetition option and consumes STOP. -/
theorem element {depth : Nat} {e : Footer.SchemaElement}
    (nesting : reader.limits.maxDepth = depth + 1)
    (index : IndexedFieldsWire reader.mode reader.limits depth 0 offset bytes spans)
    (count : spans.length ≤ reader.limits.maxStructFields)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (fields : SchemaFields types reader spans e) :
    readSchemaElement reader offset = .ok (e, offset + bytes.length) :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.element nesting index count at_ fields

/-- Project the actual plaintext metadata from the exact compatible Compact span. -/
theorem readMetadataPrefix
    (wire : MetadataWire types reader offset stop m) :
    Footer.readMetadataPrefix reader offset = .ok (m, stop) :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.readMetadataPrefix wire

/-- The pinned flat grammar has no root repetition field. -/
theorem strict_root (w : FlatMetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} (first : m.schema.head? = some root) (group : root.physicalType = none) :
    root.repetition = none :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.strict_root w first group

/-- Only the omitted and explicit REQUIRED forms can describe a group root. -/
theorem root_repetition (w : MetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} (first : m.schema.head? = some root) (group : root.physicalType = none) :
    root.repetition = none ∨ root.repetition = some .required :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.root_repetition w first group

/-- For a flat schema the omitted root repetition exactly characterizes strict evidence. -/
theorem strict_iff (w : MetadataWire types reader offset stop m)
    {root : Footer.SchemaElement} {rest : List Footer.SchemaElement}
    (shape : m.schema = root :: rest) (group : root.physicalType = none)
    (leaves : ∀ e ∈ rest, e.physicalType ≠ none) :
    FlatMetadataWire types reader offset stop m ↔ root.repetition = none :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.strict_iff w shape group leaves

/-- Any witnessed repetition code on a group root is exactly zero. -/
theorem root_code {e : Footer.SchemaElement} {code : Int}
    (w : SchemaFields types reader spans e) (group : e.physicalType = none)
    (rep : FieldAt reader spans 3 .i32 (IntWire reader .i32) code) : code = 0 :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.root_code w group rep

/-- The existing semantic validator rejects OPTIONAL and REPEATED group roots. -/
theorem rejects_root {root : Footer.SchemaElement} {rest : List Footer.SchemaElement}
    (h : root.repetition = some .optional ∨ root.repetition = some .repeated) (depth : Nat) :
    Footer.schemaLeaves depth (root :: rest) = .error .schema :=
  Proofs.Formats.Parquet.Footer.Wire.Compatible.rejects_root h depth

end Silmaril.Formats.Parquet.Footer.Wire.Compatible
