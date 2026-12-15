module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Columns
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows.Projection
import Silmaril.Formats.Feather.V2.Recursive.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows

open Silmaril.Formats
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Rows (Source)

variable {limits : Limits} {input : KBytes} (w : Source limits input)

public theorem structural :
    ∃ f, readFirst limits input = .ok f ∧ w.Matches f := by
  obtain ⟨f, eq, sch, off, hdr, ls, stop, endEq⟩ :=
    Feather.V2.Recursive.Batch.first_eq w.leading w.depthBound w.fieldBound w.arity w.frame w.complete
  have len : f.batch.header.bodyLength = w.len := congrArg (·.bodyLength) hdr
  have size : f.batch.metadataSize = w.size := by
    unfold Frame.next Frame.bodyStart at endEq
    omega
  have body := ((Arrow.readBody_iff ..).mp f.batch.body_read).2.2.2.2
  refine ⟨f, eq, sch, off, hdr, ?_, ls, stop, endEq⟩
  simpa [Source.body, Feather.V2.Recursive.Batch.bodySlice, size, len, off] using body

private theorem decode_iff {f : First limits input} (hf : w.Matches f) (p : Semantics.Observation) :
    Semantics.decode f.batch = .ok p ↔ w.Physical p := by
  obtain ⟨schema, _, hdr, body, layouts, _⟩ := hf
  have count : f.batch.header.rowCount = w.record.rowCount := congrArg (·.rowCount) hdr
  constructor
  · intro read
    have wire := Semantics.decode_wire read
    refine ⟨wire.rowCount.trans count, ?_⟩
    simpa only [layouts, schema, body, count] using wire.columns
  · rintro ⟨height, columns⟩
    have eq := columns_eq w.complete.forest columns
    change Semantics.decodeColumns (Semantics.decodeColumn w.body limits.schema.depth
      (Array.replicate w.record.rowCount true)) 0 w.schema.fields w.layouts = _ at eq
    unfold Semantics.decode Semantics.decodeWith
    simp only [layouts, schema, body, count]
    unfold Semantics.decodeColumns Semantics.decodeColumn at eq
    erw [eq]
    simp [bind, Except.bind, pure, Except.pure, ← height]

private theorem semantic {f : First limits input} (first : readFirst limits input = .ok f) :
    Semantics.readFirst limits input =
      (Semantics.decode f.batch).map (fun p => (f, p)) := by
  unfold readFirst at first
  simp [Semantics.readFirst, Semantics.readFirstFor, first, Except.mapError, bind, Except.bind]
  cases Semantics.decode f.batch <;> rfl

public theorem physical_iff (p : Semantics.Observation) :
    (∃ f, Semantics.readFirst limits input = .ok (f, p)) ↔ w.Physical p := by
  obtain ⟨f, first, hf⟩ := structural w
  rw [semantic first, ← decode_iff w hf]
  cases Semantics.decode f.batch <;> simp [Except.map]

public theorem first_eq {p : Semantics.Observation} (h : w.Physical p) :
    ∃ f out, w.Matches f ∧ Semantics.readFirst limits input = .ok (f, p) ∧
      Rows.readFirst limits input = .ok (f, out) ∧ Rows.ProjectionWire p out ∧
      Rows.ObservationWire f.batch out := by
  obtain ⟨f, first, hf⟩ := structural w
  have read := (decode_iff w hf p).mpr h
  have phys : Semantics.readFirst limits input = .ok (f, p) := by rw [semantic first, read]; rfl
  obtain ⟨out, project⟩ := Rows.project_total (Semantics.decode_wire read)
  have result : Rows.readFirst limits input = .ok (f, out) := by
    unfold Semantics.readFirst at phys
    simp [Rows.readFirst, Rows.readFirstFor, phys, project, bind, Except.bind, Except.mapError, pure, Except.pure]
  exact ⟨f, out, hf, phys, result, Rows.project_wire project, Rows.readFirst_wire result⟩

public theorem exact_rows {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (rows : Rows.ProjectionWire p out) :
    ∃ f, w.Matches f ∧ Semantics.readFirst limits input = .ok (f, p) ∧
      Rows.readFirst limits input = .ok (f, out) ∧ out.rows.length = w.record.rowCount ∧
      ∀ row ∈ out.rows, Rows.RowFits w.schema.fields row := by
  obtain ⟨f, x, hf, phys, read, slots, wire⟩ := first_eq w h
  cases projection_unique slots rows
  exact ⟨f, hf, phys, read, wire.count.trans (congrArg (·.rowCount) hf.2.2.1),
    hf.1 ▸ wire.typed⟩

public theorem rows_iff (out : Rows.Observation) :
    (∃ f, Rows.readFirst limits input = .ok (f, out)) ↔
      ∃ p, w.Physical p ∧ Rows.ProjectionWire p out := by
  constructor
  · rintro ⟨f, read⟩
    cases source : Semantics.readFirst limits input with
    | error e => rw [Rows.readFirst_source_error source] at read; contradiction
    | ok pair =>
      obtain ⟨g, p⟩ := pair
      have physical := (physical_iff w p).mp ⟨g, source⟩
      obtain ⟨_, x, _, _, result, slots, _⟩ := first_eq w physical
      have same : x = out := congrArg Prod.snd (Except.ok.inj (result.symm.trans read))
      exact ⟨p, physical, same ▸ slots⟩
  · rintro ⟨p, physical, slots⟩
    obtain ⟨f, _, _, read, _⟩ := exact_rows w physical slots
    exact ⟨f, read⟩

public theorem refused_iff :
    (∃ e, Semantics.readFirst limits input = .error e ∧
      Rows.readFirst limits input = .error (.source e)) ↔ ¬ ∃ p, w.Physical p := by
  constructor
  · rintro ⟨e, err, _⟩ ⟨p, h⟩
    obtain ⟨f, read⟩ := (physical_iff w p).mpr h
    rw [err] at read
    contradiction
  · intro bad
    cases eq : Semantics.readFirst limits input with
    | error e => exact ⟨e, rfl, Rows.readFirst_source_error eq⟩
    | ok pair =>
      obtain ⟨f, p⟩ := pair
      exact (bad ⟨p, (physical_iff w p).mp ⟨f, eq⟩⟩).elim

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows
