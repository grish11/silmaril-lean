module

public import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms

public section

namespace Silmaril.Formats.Parquet.Snapshot

/-- Plaintext framing, an independent encoding of the complete advertised
slice and flat INT32 validation suffice to open a strict snapshot. -/
theorem check_flat_int32_wire {Failure : Type*} {limits : Limits} {bytes : Bytes}
    {span : Footer.Span} {metadata : Footer.Metadata}
    (framed : Footer.Framed limits.footer.maxFooterBytes bytes span)
    (wire : Footer.Wire.Int32MetadataWire
      ⟨Footer.fileBytes bytes span.start span.stop, limits.footer.compact, limits.footer.varintMode⟩
      0 (Footer.footerLength bytes) metadata)
    (valid : Footer.FlatInt32Valid span.start limits.maxSchemaDepth metadata) :
    ∃ snapshot, check (Failure := Failure) limits bytes = .ok snapshot ∧
      snapshot.bytes = bytes ∧ snapshot.footer = span ∧ snapshot.metadata = metadata :=
  check_flat_int32 framed (Footer.Wire.readMetadataPrefix_wire wire) valid

/-- Exact Compact bytes and strict flat mixed footer invariants imply snapshot success. -/
theorem check_flat_typed_wire {types : List String → Footer.FlatType} {Failure : Type*} {limits : Limits} {bytes : Bytes}
    {span : Footer.Span} {metadata : Footer.Metadata}
    (framed : Footer.Framed limits.footer.maxFooterBytes bytes span)
    (wire : Footer.Wire.FlatMetadataWire types
      ⟨Footer.fileBytes bytes span.start span.stop, limits.footer.compact, limits.footer.varintMode⟩
      0 (Footer.footerLength bytes) metadata)
    (valid : Footer.FlatTypedValid types span.start limits.maxSchemaDepth metadata) :
    ∃ snapshot, check (Failure := Failure) limits bytes = .ok snapshot ∧
      snapshot.bytes = bytes ∧ snapshot.footer = span ∧ snapshot.metadata = metadata :=
  check_flat_typed framed (Footer.Wire.readMetadataPrefix_flat wire) valid

end Silmaril.Formats.Parquet.Snapshot
