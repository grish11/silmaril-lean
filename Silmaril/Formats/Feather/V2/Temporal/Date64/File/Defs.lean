module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Defs
public import Silmaril.Formats.Arrow.DateFile.Defs

/-! Independent IPC V5 index and selected record windows for one
nullable DATE64 column. The footer indexes byte extents, not values.
An indexed read need not inspect other record prefixes or payloads. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.File

open Arrow

def field (name : String) : DateStream.Field := ⟨name, true, .millisecond⟩

/-- Original file envelope, matching logical schemas, contiguous block
coverage and the end marker immediately before the footer. -/
structure IndexAt (limits : Limits) (input : KBytes) (name : String) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  blocks : List FileBlock
  footer : Metadata.Date64.FooterAt limits (input.slice span.start span.length) name blocks
  schemaSize : Nat
  schemaPrefix : EnvelopeWire limits input.toList 8 (.metadata schemaSize)
  schema : Metadata.Date64.SchemaMessage limits (input.slice 16 schemaSize) name
  fits : FileReader.BlocksFit span.start (16 + schemaSize) blocks
  eos : EnvelopeWire limits input.toList (span.start - 8) .eos

/-- The selected prefix, uncompressed metadata and original body.
Divisibility of present words is a separate semantic condition. -/
structure BlockAt (limits : Limits) (input : KBytes) (block : FileBlock) (xs : Millis) where
  envelope : EnvelopeWire limits input.toList block.offset (.metadata (block.metadataLength - 8))
  record : RecordAt limits (DateFile.metadataSlice input block) (DateFile.bodySlice input block) xs

end Silmaril.Formats.Feather.V2.Temporal.Date64.File
