module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Bridge.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge

open Silmaril.Formats Parquet MapFile.V2Plain MapFile.V2Plain.ToArrow
open ToArrow.Ipc ToArrow.Ipc.Bridge Arrow.RecursiveSchema.Stream

variable {t : Caps} {n : Nat} {name : String} {ps : Groups}

private theorem singletons (rs : List MapFile.V2Plain.Row) : (observation rs).rows.flatten = rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih => simpa [observation] using congrArg (x :: ·) ih

public theorem encode_events (ok : Admitted ps) :
    encode t n (events name ps ok) = (StreamWriter.emit t n name ps).mapError .target := by
  unfold encode events
  simp only [Events.declarations_signature, ToArrow.erase_groups, List.map_map, Function.comp_def,
    singletons, List.map_id']
  simp [ToArrow.schema, parent, entries, key, value, Events.fieldName]

variable {l : Limits} {r : Root}

public theorem convert_iff (f : File l r) (bound : f.toOrigin.admitted) {out : KBytes} :
    convert r l t n f.bytes = .ok out ↔
      Admitted f.parts ∧ StreamWriter.Fits t n f.names.outer f.parts ∧
        out = StreamWriter.bytes f.names.outer f.parts := by
  unfold convert
  by_cases ok : Admitted f.parts
  · rw [(ToArrow.eos f bound ok).1, encode_events, ← StreamWriter.emit_iff]
    cases StreamWriter.emit t n f.names.outer f.parts <;> simp [Except.mapError, ok]
  · rw [(ToArrow.duplicate_iff f bound).mpr ok]
    simp [encode, ok]

public theorem target_error (f : File l r) (bound : f.toOrigin.admitted) (ok : Admitted f.parts)
    (short : ¬ StreamWriter.Fits t n f.names.outer f.parts) :
    ∃ cause, convert r l t n f.bytes = .error (.target cause) := by
  rw [convert, (ToArrow.eos f bound ok).1, encode_events]
  cases e : StreamWriter.emit t n f.names.outer f.parts with
  | error cause => exact ⟨cause, rfl⟩
  | ok out => exact (short (StreamWriter.emit_iff.mp e).1).elim

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge
