module

public import Silmaril.Formats.Parquet.Snapshot.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import all Silmaril.Formats.Parquet.Snapshot.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.Footer

open Silmaril.Formats Parquet Snapshot

variable {Failure : Type*}

theorem check_footer {limits : Limits} {bytes : Bytes} {snapshot : Checked}
    (opened : check (Failure := Failure) limits bytes = .ok snapshot) :
    Footer.readFooter limits.footer bytes = .ok (snapshot.footer, snapshot.metadata) := by
  cases footer : Footer.readFooter limits.footer bytes with
  | error cause => simp [check, footer, Except.mapError, bind, Except.bind] at opened
  | ok pair =>
    obtain ⟨span, metadata⟩ := pair
    cases validated : Footer.validate span.start limits.maxSchemaDepth metadata with
    | error cause => simp [check, footer, validated, Except.mapError, bind, Except.bind] at opened
    | ok result =>
      cases result
      simp [check, footer, validated, Except.mapError, bind, Except.bind, pure, Except.pure] at opened
      subst snapshot
      rfl

theorem check_flat_typed {types : List String → Footer.FlatType} {limits : Limits} {bytes : Bytes} {span : Footer.Span} {metadata : Footer.Metadata}
    (framed : Footer.Framed limits.footer.maxFooterBytes bytes span)
    (parsed : Footer.readMetadataPrefix
      ⟨Footer.fileBytes bytes span.start span.stop, limits.footer.compact, limits.footer.varintMode⟩ 0 =
        .ok (metadata, Footer.footerLength bytes))
    (valid : Footer.FlatTypedValid types span.start limits.maxSchemaDepth metadata) :
    ∃ snapshot, check (Failure := Failure) limits bytes = .ok snapshot ∧
      snapshot.bytes = bytes ∧ snapshot.footer = span ∧ snapshot.metadata = metadata := by
  have footer := Footer.readFooter_ok_iff.mpr ⟨framed, _, Footer.framed_slice framed, parsed⟩
  refine ⟨⟨bytes, span, metadata, metadata.rowGroups.toArray, false, false⟩, ?_, rfl, rfl, rfl⟩
  simp only [check, footer, Footer.validate_flat_typed valid, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.Snapshot.Footer
