module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Examples
public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs
import all Silmaril.Formats.Arrow.MetadataWriter.Float64Schema.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Double
open Parquet.WholeFile.Ordered.V2Double.Ipc.Record
open Parquet.WholeFile.Ordered.V2Double.Examples (schema batch source limits slots)
open Arrow.MetadataWriter

private abbrev exactLimit : Budget :=
  { schema.ipc := ⟨152, 32, 1, 3, 1⟩, schema.depth := 1, slots := 3 }

private theorem caps : Bounds exactLimit schema 3 :=
  ⟨by constructor <;> decide +kernel, by constructor <;> decide +kernel, by decide⟩

public theorem original (later : Bool) :
    let l : Budget := { schema.ipc := ⟨152, 32, 1, 3, 1⟩, schema.depth := 1, slots := 3 }
    let g := batch later
    readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ ∧
      emit l g = .ok (wire g) ∧ (wire g).len = 336 ∧
      read l (wire g) = .ok ⟨[⟨"d", true⟩], 3, (slots later).map (fun x => [x]), 328⟩ := by
  have req : Required (batch later) := by simp [Required, schema]
  have size := wire_length (batch later) req caps
  have n : (wire (batch later)).len = 336 := size.trans (by cases later <;> decide +kernel)
  have back := read_wire (batch later) req caps
  rw [n] at back
  exact ⟨Parquet.WholeFile.Ordered.V2Double.Examples.original.2, emit_wire _ req caps, n, back⟩

set_option maxRecDepth 4096 in
public theorem wrong_precision :
    Float64Schema.readSchema {} (Float32Schema.header [⟨"d", true⟩]) =
      .error (.unsupported (.fieldType 3)) := by rfl

public theorem short_body :
    let l : Budget := { schema.ipc := ⟨152, 31, 1, 3, 1⟩, schema.depth := 1, slots := 3 }
    emit l (batch false) = .error (.write (.ipc (.limit .bodyBytes))) := by
  let l : Budget := {exactLimit with schema.ipc.bodyBytes := 31}
  have h : Float64Schema.SchemaBounds l.schema.ipc (fields schema) := by constructor <;> decide +kernel
  obtain ⟨b, bound, decl, _⟩ := Float64Schema.bind_schema h (Float64Schema.header_wf _) .self
  change Ipc.Record.emit l _ = _
  simp only [Ipc.Record.emit, show l.schema.ipc.batches ≠ 0 by decide, ↓reduceIte,
    Float64Schema.emit_schema h, bound, Except.mapError, bind, Except.bind, carrier_eq b decl]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Fixture
