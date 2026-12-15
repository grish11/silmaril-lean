module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Defs

/-! Independent index and per-block choices. Each compressed record carries
its own bounded dictionary-free expansion witness. A physical witness may
contain invalid Time ticks or fractional DATE64 days. Value checks
apply only to present slots and remain separate from local limits. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch

open Arrow hiding Limits
open Date64.Mixed.Dispatch (Limits Codec compressedTag)

structure Entry where
  block : FileBlock
  codec : Codec
  logicalBytes : Nat
  batch : File.Batch

/-- The tag and logical extent come from the independent witness for
the same original metadata and indexed body. No unvisited block is needed. -/
inductive BlockAt (limits : Limits) {input : KBytes} {ix : File.Index}
    (w : File.IndexAt limits.observation.ipc input ix) : Entry → Prop where
  | plain {b x} : File.BlockAt w b x → BlockAt limits w ⟨b, .plain, b.bodyLength, x⟩
  | compressed {b} :
      EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)) →
      (r : Compressed.RecordAt limits (input.slice 16 w.schemaSize)
        (DateFile.metadataSlice input b) (DateFile.bodySlice input b)) →
      BlockAt limits w ⟨b, compressedTag r.codec, r.padded, ⟨r.batch.rowCount, r.values⟩⟩

/-- One tagged witness per original footer entry, in order. -/
structure FileAt (limits : Limits) (input : KBytes) (ix : File.Index) (es : List Entry) where
  index : File.IndexAt limits.observation.ipc input ix
  order : es.map Entry.block = ix.blocks
  records : ∀ e ∈ es, BlockAt limits index e

/-- Plain bodies have no tree guard. Compressed bodies pay the guard
on their original slice and the cap on repacked, individually padded bytes. -/
def LocalFits (limits : Limits) (input : KBytes) (e : Entry) : Prop :=
  e.codec.Fits (DateFile.bodySlice input e.block) ∧ e.logicalBytes ≤ limits.observation.ipc.bodyBytes

def totalRows (es : List Entry) : Nat := (es.map fun e => e.batch.rows).sum

end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch
