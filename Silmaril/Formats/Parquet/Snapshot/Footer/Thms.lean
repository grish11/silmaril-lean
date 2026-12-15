module

public import Silmaril.Formats.Parquet.Snapshot.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.Footer

public section

namespace Silmaril.Formats.Parquet.Snapshot

variable {Failure : Type*}

/-- The checked snapshot exposes the original footer span and parsed metadata. -/
theorem check_footer {limits : Limits} {bytes : Bytes} {snapshot : Checked}
    (opened : check (Failure := Failure) limits bytes = .ok snapshot) :
    Footer.readFooter limits.footer bytes = .ok (snapshot.footer, snapshot.metadata) :=
  Proofs.Formats.Parquet.Snapshot.Footer.check_footer opened

/-- Given framing and exact Compact metadata consumption on the advertised slice,
independent flat INT32 footer invariants imply strict snapshot success. -/
theorem check_flat_int32 {limits : Limits} {bytes : Bytes} {span : Footer.Span} {metadata : Footer.Metadata}
    (framed : Footer.Framed limits.footer.maxFooterBytes bytes span)
    (parsed : Footer.readMetadataPrefix
      ⟨Footer.fileBytes bytes span.start span.stop, limits.footer.compact, limits.footer.varintMode⟩ 0 =
        .ok (metadata, Footer.footerLength bytes))
    (valid : Footer.FlatInt32Valid span.start limits.maxSchemaDepth metadata) :
    ∃ snapshot, check (Failure := Failure) limits bytes = .ok snapshot ∧
      snapshot.bytes = bytes ∧ snapshot.footer = span ∧ snapshot.metadata = metadata :=
  Proofs.Formats.Parquet.Snapshot.Footer.check_flat_typed framed parsed valid

/-- The same strict open for paths carrying either supported physical type. -/
theorem check_flat_typed {types : List String → Footer.FlatType} {limits : Limits} {bytes : Bytes} {span : Footer.Span} {metadata : Footer.Metadata}
    (framed : Footer.Framed limits.footer.maxFooterBytes bytes span)
    (parsed : Footer.readMetadataPrefix
      ⟨Footer.fileBytes bytes span.start span.stop, limits.footer.compact, limits.footer.varintMode⟩ 0 =
        .ok (metadata, Footer.footerLength bytes))
    (valid : Footer.FlatTypedValid types span.start limits.maxSchemaDepth metadata) :
    ∃ snapshot, check (Failure := Failure) limits bytes = .ok snapshot ∧
      snapshot.bytes = bytes ∧ snapshot.footer = span ∧ snapshot.metadata = metadata :=
  Proofs.Formats.Parquet.Snapshot.Footer.check_flat_typed framed parsed valid

end Silmaril.Formats.Parquet.Snapshot
