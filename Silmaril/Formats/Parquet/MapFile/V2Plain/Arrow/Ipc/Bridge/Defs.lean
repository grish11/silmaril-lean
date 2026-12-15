module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Defs

/-! Opt-in conversion of a complete canonical Parquet MAP to one
uncompressed Arrow IPC stream. No intermediate bytes are returned. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge

open Arrow.RecursiveSchema.Stream

inductive Refusal where
  | input (cause : ToArrow.Refusal)
  | profile
  | target (cause : StreamWriter.Refusal)
  deriving DecidableEq, Repr

/-- A single canonical column. Flatten only the singleton cell lists
within each batch, retaining the outer cuts and the nullable cells. -/
def encode (t : Caps) (entryCap : Nat) : ToArrow.Stream → Except Refusal KBytes
  | .error e => .error (.input e)
  | .ok ⟨s, trace⟩ =>
    match trace.termination, Events.declarations s with
    | .eos, [(some name, .node (some parentName) true (.map false)
        [.node (some "entries") false .struct
          [.node (some "key") false .int32 [], .node (some "value") true .int32 []]])] =>
      if name = parentName then
        let parts := (trace.batches.map Events.eraseBatchWith).map (·.rows.flatten)
        (StreamWriter.emit t entryCap name parts).mapError .target
      else .error .profile
    | _, _ => .error .profile

/-- The typed reader checks uniqueness only after native EOS. -/
def convert (r : Root) (l : Limits) (t : Caps) (entryCap : Nat) (src : Bytes) :=
  encode t entryCap (ToArrow.read r l src)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge
