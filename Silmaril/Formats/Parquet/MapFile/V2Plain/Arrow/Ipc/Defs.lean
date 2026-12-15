module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Reader.Defs

/-! Opt-in Arrow IPC stream input for the canonical signed Map event
profile. The public Map reader supplies both schema and record decoding. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc

open Feather.V2
open Arrow.ListInt32.Stream (BatchError)

structure Caps where
  record : Arrow.ListInt32.Stream.Limits := {}
  maxBytes : Nat := 256 * 1024 * 1024

def field (name : String) : MapInt32.Field := ⟨name, "entries", "key", "value", false⟩

inductive Error where
  | source
  | byteLimit
  | schemaEnvelope (cause : Arrow.Error)
  | expectedSchema
  | schema (cause : Arrow.Error)
  | profile
  | record (ordinal cursor : Nat) (cause : BatchError)
  | duplicate
  deriving DecidableEq, Repr

/-- A nonempty parent avoids conflating an absent name with a present empty one. -/
def start (l : Caps) (s : KBytes) : Except Error (String × Nat) := do
  if !s.wf then throw .source
  if l.maxBytes < s.len then throw .byteLimit
  let .metadata n ← (Arrow.readEnvelope l.record.ipc s 0).mapError .schemaEnvelope | throw .expectedSchema
  let f ← (MapInt32.readSchema l.record.ipc (s.slice 8 n)).mapError .schema
  if f.name = "" ∨ f ≠ field f.name then throw .profile
  return (f.name, 8 + n)

def next (b : MapInt32.Batch) := b.offset + 8 + b.metadataSize + b.bodyLength

/-- Even when the record budget is exhausted the terminal marker is mandatory. -/
def terminal (l : Caps) (s : KBytes) (j pos : Nat) : Except Error Bool := do
  match ← (Arrow.readEnvelope l.record.ipc s pos).mapError (fun e => .record j pos (.envelope e)) with
  | .metadata _ => return false
  | .eos =>
    if pos + 8 ≠ s.len then throw (.record j pos .trailingBytes)
    return true

def records (l : Caps) (s : KBytes) (name : String) (j pos rows entries : Nat) :
    Nat → Except Error (List MapInt32.Batch)
  | 0 => do
    if ← terminal l s j pos then return []
    throw (.record j pos .batchLimit)
  | fuel + 1 => do
    if ← terminal l s j pos then return []
    let b ← (MapInt32.readRecord l.record (field name) s rows entries pos).mapError (.record j pos)
    let more ← records l s name (j + 1) (next b) (rows + b.rows.length) (entries + b.entryCount) fuel
    return b :: more

/-- Physical pairs can include duplicates. Hidden entries also consume the entry budget. -/
def physical (l : Caps) (s : KBytes) : Except Error (String × List MapInt32.Batch) := do
  let (name, at_) ← start l s
  let bs ← records l s name 0 at_ 0 0 l.record.ipc.batches
  return (name, bs)

def groups (bs : List MapInt32.Batch) : Groups := bs.map (·.rows)

structure Logical where
  name : String
  parts : Groups
  distinct : Admitted parts

def Logical.events (x : Logical) : Stream := ToArrow.events x.name x.parts x.distinct

/-- Check uniqueness of visible entries only after exact physical EOS. -/
def read (l : Caps) (s : KBytes) : Except Error Logical := do
  let (name, bs) ← physical l s
  if ok : Admitted (groups bs) then return ⟨name, groups bs, ok⟩
  else throw .duplicate

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc
