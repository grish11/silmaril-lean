module

public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import Silmaril.Formats.Feather.V2.Recursive.Batch.Thms
import Silmaril.Formats.Feather.V2.Recursive.Rows.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Position

open Silmaril.Formats
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Position

variable {limits : Limits} {schema : Arrow.RecursiveSchema.Schema} {input : KBytes} {off : Nat}
  (w : RecordAt limits schema input off) {f : Frame limits schema input off}

public theorem frame_eq :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f :=
  Feather.V2.Recursive.Batch.frame_eq w.frame w.complete

public theorem charge :
    w.record.rowCount ≤ limits.schema.ipc.rows ∧
      w.stop.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧ w.stop.slots ≤ limits.slots := by
  obtain ⟨_, _, eq, bound, _⟩ := Feather.V2.Recursive.Batch.exhaustion w.complete
  exact ⟨w.frame.metadata.budget, eq, bound⟩

public theorem region {b : Arrow.Buffer} (mem : b ∈ w.record.buffers) :
    let start := off + 8 + w.size
    start + b.offset + b.length ≤ start + w.len ∧
      (Arrow.Body.sliceBuffer w.body b).toList = (input.toList.drop (start + b.offset)).take b.length :=
  Feather.V2.Recursive.Batch.absolute w.frame w.complete mem

private theorem physical_iff (hf : w.Matches f) (p : Semantics.Observation) :
    Semantics.decode f = .ok p ↔ w.Physical p := by
  obtain ⟨_, hdr, body, layouts, _⟩ := hf
  have count : f.header.rowCount = w.record.rowCount := congrArg (·.rowCount) hdr
  constructor
  · intro read
    have wire := Semantics.decode_wire read
    exact ⟨wire.rowCount.trans count, by simpa only [layouts, body, count] using wire.columns⟩
  · rintro ⟨height, columns⟩
    have eq := Feather.V2.Recursive.Rows.columns_eq w.complete.forest columns
    change Semantics.decodeColumns (Semantics.decodeColumn w.body limits.schema.depth
      (Array.replicate w.record.rowCount true)) 0 schema.fields w.layouts = _ at eq
    unfold Semantics.decode Semantics.decodeWith
    simp only [layouts, body, count]
    unfold Semantics.decodeColumns Semantics.decodeColumn at eq
    erw [eq]
    simp [bind, Except.bind, pure, Except.pure, ← height]

public theorem decode_iff :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f ∧
      (∀ p, Semantics.decode f = .ok p ↔ w.Physical p) ∧
      (∀ out, Rows.decode f = .ok out ↔ ∃ p, w.Physical p ∧ Rows.ProjectionWire p out) := by
  obtain ⟨f, read, hf⟩ := frame_eq w
  have phys := physical_iff w hf
  refine ⟨f, read, hf, phys, fun out => ⟨?_, ?_⟩⟩
  · intro result
    cases eq : Semantics.decode f with
    | error e => rw [Rows.decode_source_error eq] at result; contradiction
    | ok p =>
      have pr : Rows.project limits.schema.depth p = .ok out := by
        simpa [Rows.decode, eq, Except.mapError, bind, Except.bind] using result
      exact ⟨p, (phys p).mp eq, Rows.project_wire pr⟩
  · rintro ⟨p, hp, slots⟩
    have eq := (phys p).mpr hp
    have project := (Feather.V2.Recursive.Rows.project_iff (Semantics.decode_wire eq) out).mpr slots
    simp [Rows.decode, eq, Except.mapError, bind, Except.bind, project]

public theorem total {p : Semantics.Observation} (h : w.Physical p) :
    ∃ out, Rows.ProjectionWire p out := by
  obtain ⟨f, _, hf⟩ := frame_eq w
  obtain ⟨out, read⟩ := Rows.project_total (Semantics.decode_wire ((physical_iff w hf p).mpr h))
  exact ⟨out, Rows.project_wire read⟩

public theorem exact_rows {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    ∃ f, readFrame limits schema input off = .ok f ∧ w.Matches f ∧
      Semantics.decode f = .ok p ∧ Rows.decode f = .ok out ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row := by
  obtain ⟨f, read, hf, phys, logical⟩ := decode_iff w
  have rows := (logical out).mpr ⟨p, h, slots⟩
  have wire := Rows.decode_wire rows
  exact ⟨f, read, hf, (phys p).mpr h, rows,
    wire.count.trans (congrArg (·.rowCount) hf.2.1), wire.typed⟩

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Position
