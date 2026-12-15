module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Defs

/-! Independent IPC V5 footer tables for mixed temporal columns.
The embedded and footer schemas may encode MILLISECOND differently. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed

open Arrow V1.FlatBuffers
open V1 (FBTable)

structure FooterAt (limits : Limits) (s : KBytes) (logical : SchemaReader.Schema) (blocks : List FileBlock) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : RootAt limits s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : SchemaAt limits s payload logical
  dictionaries : EmptyVector s root 2 24
  vector : VectorAt s root 3 24 8 first blocks.length
  budget : blocks.length ≤ limits.batches
  entries : List.Forall₂ (fun i block => BlockAt s (first + 24 * i) block)
    (List.range blocks.length) blocks

end Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed
