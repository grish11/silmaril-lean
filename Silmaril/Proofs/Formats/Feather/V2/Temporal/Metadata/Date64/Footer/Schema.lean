module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64

variable {limits : Limits} {s : KBytes} {name : String}

public theorem read_footer {blocks : List FileBlock} (w : FooterAt limits s name blocks) :
    SchemaReader.readFileFooter limits s = .ok ⟨schema name, blocks⟩ := by
  have h := w.header
  have root : fileFooterTable limits s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [SchemaReader.readFileFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom,
    link w.schemaRef, require, layout h.source w.layout, millisecond_schema h.source w.layout w.schema,
    fileRecordBlocks, elements w.vector, Nat.not_lt.mpr w.budget, entries, bind, Except.bind,
    pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64
