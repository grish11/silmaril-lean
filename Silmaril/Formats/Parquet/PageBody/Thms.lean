module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Plain.Defs
import Silmaril.Proofs.Formats.Parquet.PageBody.Bridge
import Silmaril.Proofs.Formats.Parquet.PageBody.Plain

/-! Bridges from the existing payload decoder, page preparation and admitted
PLAIN callback to the independently specified page-body relation. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

/-- `Payload.Decodes` agrees with `Expands` on the specified codecs. -/
theorem decodes_expands {expected : Nat} {codec : Payload.Codec} {input out : List UInt8}
    (decodes : Payload.Decodes expected codec input out) (specified : Specified codec) :
    Expands codec input out :=
  Proofs.Formats.Parquet.PageBody.decodes_expands decodes specified

/-- For UNCOMPRESSED and LZ4_RAW the payload decoder succeeds exactly on the
`Expands` relation at the declared sizes, within the separate resource limits. -/
theorem decode_specified_iff {bounds : Payload.Bounds} {codec : Payload.Codec}
    (specified : Specified codec) {input out : List UInt8} :
    Payload.decode bounds codec.id input = .ok out ↔
      Expands codec input out ∧ input.length = bounds.compressedSize ∧
        bounds.compressedSize ≤ bounds.compressedLimit ∧ out.length = bounds.expectedSize ∧
        bounds.expectedSize ≤ bounds.outputLimit :=
  Proofs.Formats.Parquet.PageBody.decode_specified_iff specified

/-- A prepared V1 page's whole body is the specified expansion of the stored body. -/
theorem prepared_v1_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {definitionEncoding repetitionEncoding : Int}
    (version : params.version = .v1 definitionEncoding repetitionEncoding)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ body sections, Holds params.codec params.sizes params.version source.toList (.v1 body) ∧
      FlatPage.split layout limits.levels.bytes (.v1 (Silmaril.Formats.Bytes.ofList body)) = .ok sections ∧
      FlatPage.readMask layout params.numValues limits.levels sections.definitions = .ok page.mask ∧
      page.scalars = sections.scalars :=
  Proofs.Formats.Parquet.PageBody.prepared_v1_holds version wire specified

/-- A prepared V2 page keeps its raw level prefix, and its value bytes are the
flag-selected specified expansion of the stored suffix. -/
theorem prepared_v2_holds {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {layout : FlatPage.Layout} {source : Silmaril.Formats.Bytes} {page : ScalarPage.Prepared}
    {nulls rows repetitionBytes definitionBytes : Nat} {isCompressed : Option Bool}
    (version : params.version = .v2 nulls rows repetitionBytes definitionBytes isCompressed)
    (wire : ScalarPage.PreparedWire params limits layout source page)
    (specified : ∀ codec, Payload.Codec.ofId params.codec = some codec → Specified codec) :
    ∃ definitions : Silmaril.Formats.Bytes,
      Holds params.codec params.sizes params.version source.toList
        (.v2 definitions.toList page.scalars.toList) ∧
      FlatPage.readMask layout params.numValues limits.levels definitions = .ok page.mask :=
  Proofs.Formats.Parquet.PageBody.prepared_v2_holds version wire specified

/-- Page validation enforces the separate resource limits. -/
theorem validateFor_fits {encoding : Int} {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {source : Silmaril.Formats.Bytes} {layout : FlatPage.Layout}
    (valid : ScalarPage.validateFor encoding params limits source = .ok layout) :
    Fits limits params.sizes :=
  Proofs.Formats.Parquet.PageBody.validateFor_fits valid

/-- The existing admitted PLAIN BYTE_ARRAY page callback supplies the
source-bound page-body relation for its exact framed body under the footer
codec, within its resource limits, whenever that codec is specified. -/
theorem byteArray_decodePage_holds {limits : Plain.ByteArray.File.Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Silmaril.Formats.Bytes}
    {frame : Page.Frame} {slots : List (Option Silmaril.Formats.Bytes)}
    (decoded : Plain.ByteArray.File.decodePage limits layout leaf metadata frame.value
      (FlatColumn.frameBody source frame) = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec frame.value = some params ∧
      Holds metadata.codec params.sizes params.version (FlatColumn.frameBody source frame).toList expanded ∧
      Fits limits.scalar params.sizes :=
  Proofs.Formats.Parquet.PageBody.byteArray_decodePage_holds decoded specified

/-- The common PLAIN page callback, for any scalar kind, supplies the page-body
relation for its exact body under the footer codec, within its limits,
whenever that codec is specified. -/
theorem plain_decodePage_holds {kind : ScalarPage.Kind} {limits : ScalarPage.Limits}
    {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {header : Page.Header} {body : Silmaril.Formats.Bytes} {slots : List (Option kind.Value)}
    (decoded : FlatColumn.Plain.decodePage kind limits layout leaf metadata header body = .ok slots)
    (specified : ∀ codec, Payload.Codec.ofId metadata.codec = some codec → Specified codec) :
    ∃ params expanded, FlatColumn.pageParameters layout metadata.codec header = some params ∧
      Holds metadata.codec params.sizes params.version body.toList expanded ∧
      Fits limits params.sizes :=
  Proofs.Formats.Parquet.PageBody.plain_decodePage_holds decoded specified

end Silmaril.Formats.Parquet.PageBody
