module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs

/-! Opt-in physical IPC output for one canonical signed Int32 Map.
The caller supplies the name and ordered record cuts. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

open Feather.V2.MapInt32 (Batch)

def rowCount (ps : Groups) := (ps.map List.length).sum
def entryCount (ps : Groups) := (ps.map fun rs => (BodyWriter.entries rs).length).sum
def recordBytes (ps : Groups) := (ps.map fun rs => 288 + RecordWriter.length rs).sum

/-- Position immediately after a prefix of records. -/
def cursor (name : String) (ps : Groups) := SchemaWriter.cursor name + recordBytes ps

def byteSize (name : String) (ps : Groups) := cursor name ps + 8

/-- Numeric preflight before constructing any frames. The schema budget
includes the full continuation, through the terminal eight bytes. -/
def Totals (l : Caps) (name : String) (ps : Groups) : Prop :=
  ps.length ≤ l.record.ipc.batches ∧ rowCount ps ≤ l.record.totalRows ∧
    entryCount ps ≤ l.record.totalChildren ∧
    SchemaWriter.Fits l name.utf8ByteSize (recordBytes ps + 8)

def PerRecord (l : Caps) (entryCap : Nat) (ps : Groups) : Prop :=
  ∀ rs ∈ ps, RecordWriter.Fits l.record.ipc entryCap rs.length (BodyWriter.entries rs).length

def Fits (l : Caps) (entryCap : Nat) (name : String) (ps : Groups) : Prop :=
  Totals l name ps ∧ PerRecord l entryCap ps

/-- Canonical spelling. There is exactly one record even for a cut
containing no rows. Only the end of the list contributes EOS. -/
def tail : Groups → KBytes
  | [] => Arrow.StreamWriter.eos
  | rs :: more => RecordWriter.frame rs ++ tail more

def bytes (name : String) (ps : Groups) := SchemaWriter.frame name (tail ps)

def placed (name : String) (pos : Nat) : Groups → List Batch
  | [] => []
  | rs :: more =>
    let b := RecordWriter.batch name pos rs
    b :: placed name (next b) more

def batches (name : String) (ps : Groups) := placed name (SchemaWriter.cursor name) ps

inductive Refusal where
  | batchLimit | rowLimit | entryLimit
  | schema (cause : SchemaWriter.Refusal)
  | record (ordinal : Nat) (cause : RecordWriter.Refusal)
  deriving DecidableEq, Repr

def check (l : Caps) (name : String) (ps : Groups) : Except Refusal Unit :=
  if l.record.ipc.batches < ps.length then .error .batchLimit
  else if l.record.totalRows < rowCount ps then .error .rowLimit
  else if l.record.totalChildren < entryCount ps then .error .entryLimit
  else (SchemaWriter.check l name.utf8ByteSize (recordBytes ps + 8)).mapError .schema

def write (l : Caps) (entryCap j : Nat) : Groups → Except Refusal KBytes
  | [] => .ok Arrow.StreamWriter.eos
  | rs :: more => do
    let first ← (RecordWriter.emit l.record.ipc entryCap rs).mapError (.record j)
    let rest ← write l entryCap (j + 1) more
    return first ++ rest

/-- Key uniqueness belongs to typed readback. Physical output preserves
all ordered pairs, including repeated keys. -/
def emit (l : Caps) (entryCap : Nat) (name : String) (ps : Groups) : Except Refusal KBytes := do
  check l name ps
  let rest ← write l entryCap 0 ps
  (SchemaWriter.prepend l name rest).mapError .schema

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
