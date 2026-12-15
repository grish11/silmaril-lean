module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! Independent original stream witnesses. A record prefix is useful
even when the next frame is malformed or the terminal marker is missing. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc

open Feather.V2

structure Header (l : Caps) (s : KBytes) (name : String) (size : Nat) : Prop where
  source : s.wf = true
  cap : s.len ≤ l.maxBytes
  envelope : Arrow.EnvelopeWire l.record.ipc s.toList 0 (.metadata size)
  schema : MapInt32.SchemaBytes l.record.ipc (s.slice 8 size) (field name)
  named : name ≠ ""

structure Record (l : Caps) (s : KBytes) (name : String) (pos : Nat) (b : MapInt32.Batch) : Prop where
  offset : b.offset = pos
  declared : b.field = field name
  payload : ∃ layout, Nonempty (MapInt32.FrameAt l.record s pos b.metadataSize b.bodyLength layout) ∧
    MapInt32.RowsAt layout (s.slice (pos + 8 + b.metadataSize) b.bodyLength) b.rows ∧
    b.entryCount = layout.entries.length

inductive Chain (l : Caps) (s : KBytes) (name : String) : Nat → Nat → List MapInt32.Batch → Prop
  | nil (pos : Nat) : Chain l s name pos pos []
  | cons {pos b stop bs} (here : Record l s name pos b)
      (rest : Chain l s name (next b) stop bs) : Chain l s name pos stop (b :: bs)

def height (bs : List MapInt32.Batch) := (bs.map (·.rows.length)).sum
def count (bs : List MapInt32.Batch) := (bs.map (·.entryCount)).sum

structure Prefix (l : Caps) (s : KBytes) (name : String) (size stop : Nat) (bs : List MapInt32.Batch) : Prop where
  header : Header l s name size
  chain : Chain l s name (8 + size) stop bs
  batches : bs.length ≤ l.record.ipc.batches
  parents : height bs ≤ l.record.totalRows
  children : count bs ≤ l.record.totalChildren

structure Wire (l : Caps) (s : KBytes) (name : String) (size stop : Nat) (bs : List MapInt32.Batch) : Prop
    extends Prefix l s name size stop bs where
  eos : Arrow.EnvelopeWire l.record.ipc s.toList stop .eos
  exactEnd : stop + 8 = s.len

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc
