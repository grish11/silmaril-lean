module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! One uncompressed, little-endian V5 Map record. The caller supplies
the schema. A record has no field names, sorting flag or terminal marker. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Feather.V2.MapInt32 (Layout Row Batch record)

/-- The shared builder pads the fixed tables and emits eleven 16-byte
structs. The resulting metadata length is 280. -/
def metadata (d : Layout) (len : Nat) := Arrow.MetadataWriter.Wire.batchBytes (record d) len

/-- Width and reader bounds for the metadata alone. -/
structure MetadataFits (l : Arrow.Limits) (d : Layout) (len : Nat) : Prop where
  metadata : 280 ≤ l.metadataBytes
  fields : 4 ≤ l.fields
  rows : d.parent.length ≤ l.rows
  body : len < 2^63
  nodes : ∀ node ∈ (record d).nodes, node.length < 2^63 ∧ node.nullCount < 2^63
  buffers : ∀ b ∈ d.buffers, b.offset < 2^63 ∧ b.length < 2^63

def limits (l : Arrow.Limits) (entryCap : Nat) : BodyWriter.Limits :=
  ⟨l.rows, entryCap, l.bodyBytes⟩

def Fits (l : Arrow.Limits) (entryCap n m : Nat) : Prop :=
  BodyWriter.Fits (limits l entryCap) n m ∧ 280 ≤ l.metadataBytes ∧ 4 ≤ l.fields

inductive Refusal where
  | body (cause : BodyWriter.Refusal)
  | metadataLimit
  | fieldLimit
  | ipc (cause : Arrow.Error)
  deriving DecidableEq, Repr

def check (l : Arrow.Limits) (entryCap n m : Nat) : Except Refusal Unit := do
  (BodyWriter.check (limits l entryCap) n m).mapError .body
  if l.metadataBytes < 280 then .error .metadataLimit
  else if l.fields < 4 then .error .fieldLimit
  else .ok ()

def length (rs : List Row) := BodyWriter.size rs.length (BodyWriter.entries rs).length

def message (rs : List Row) : Arrow.Message :=
  ⟨.recordBatch (record (BodyWriter.layout rs)), length rs⟩

/-- Exact spelling for comparison with the existing checked emitter. -/
def frame (rs : List Row) : KBytes :=
  Arrow.StreamWriter.envelopeBytes 280 ++ (metadata (BodyWriter.layout rs) (length rs) ++ BodyWriter.body rs)

def emit (l : Arrow.Limits) (entryCap : Nat) (rs : List Row) : Except Refusal KBytes := do
  check l entryCap rs.length (BodyWriter.entries rs).length
  (Arrow.StreamWriter.emitFrame l (message rs) (BodyWriter.body rs)).mapError .ipc

def batch (name : String) (pos : Nat) (rs : List Row) : Batch :=
  ⟨field name, pos, 280, length rs, (BodyWriter.entries rs).length, rs⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
