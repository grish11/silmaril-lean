module

public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Validation.FlatInt32

public section

namespace Silmaril.Formats.Parquet.Footer

/-- With room for the root and its leaves, schema traversal gives one single-name
path per INT32 leaf in schema order. -/
theorem schemaLeaves_flat_int32 {depth : Nat} {schema : List SchemaElement}
    (flat : FlatInt32Schema schema) (depthFits : 1 < depth) :
    schemaLeaves depth schema = .ok (schema.tail.map (fun l => ([l.name], PhysicalType.int32))) :=
  Proofs.Formats.Parquet.Footer.Validation.FlatInt32.schemaLeaves_flat_int32 flat depthFits

/-- Independent schema, count and interval evidence suffices for strict footer validation. -/
theorem validate_flat_int32 {start depth : Nat} {metadata : Metadata} (valid : FlatInt32Valid start depth metadata) :
    validate start depth metadata = .ok () :=
  Proofs.Formats.Parquet.Footer.Validation.FlatInt32.validate_flat_int32 valid

end Silmaril.Formats.Parquet.Footer
