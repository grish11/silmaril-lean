module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Examples
public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Examples

open Silmaril.Relational
open V2Double.Examples (batch source limits slots)
open Arrow.MetadataWriter

def budget : Budget :=
  { schema.ipc := ⟨152, 32, 1, 3, 1⟩, schema.depth := 1, slots := 3 }

/-- Both original PyArrow events individually emit one 336-byte DOUBLE stream.
The unsigned words include signed zeros and signaling and quiet NaN payloads. -/
theorem original (later : Bool) :
    let g := batch later
    readAll limits V2Double.Examples.schema (source false) = .ok ⟨V2Double.Examples.schema, ⟨[batch false, batch true], .eos⟩⟩ ∧
      emit budget g = .ok (wire g) ∧ (wire g).len = 336 ∧
      read budget (wire g) = .ok ⟨[⟨"d", true⟩], 3, (slots later).map (fun x => [x]), 328⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture.original later

/-- Synthetic schema control with the same name, nullability and type tag. -/
theorem wrong_precision :
    Float64Schema.readSchema {} (Float32Schema.header [⟨"d", true⟩]) =
      .error (.unsupported (.fieldType 3)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture.wrong_precision

/-- One byte short of the padded validity buffer and three words. -/
theorem short_body :
    emit {budget with schema.ipc.bodyBytes := 31} (batch false) =
      .error (.write (.ipc (.limit .bodyBytes))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture.short_body

/-- Synthetic IPC shapes. The Parquet profile requires at least one leaf. -/
def emptyRows : Scan.Columns V2Double.Examples.schema Cell := ⟨0, fun _ => [], fun _ => rfl⟩

def emptySchema : V2Double.Schema := ⟨0, Fin.elim0⟩

def emptyFields : Scan.Columns emptySchema Cell :=
  ⟨3, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem zero_rows :
    emit budget emptyRows = .ok (wire emptyRows) ∧
      read budget (wire emptyRows) = .ok ⟨[⟨"d", true⟩], 0, [], (wire emptyRows).len - 8⟩ := by
  have h : Required emptyRows := by simp [Required, emptyRows]
  have c : Bounds budget V2Double.Examples.schema 0 := ⟨by constructor <;> decide +kernel, by constructor <;> decide, by decide⟩
  exact ⟨emit_wire _ h c, read_wire _ h c⟩

theorem zero_fields :
    emit budget emptyFields = .ok (wire emptyFields) ∧
      read budget (wire emptyFields) = .ok ⟨[], 3, [[], [], []], (wire emptyFields).len - 8⟩ := by
  have h : Required emptyFields := fun i => Fin.elim0 i
  have c : Bounds budget emptySchema 3 := ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
  exact ⟨emit_wire _ h c, read_wire _ h c⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Examples
