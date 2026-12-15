module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Read
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Projection

/-! Typed agreement for independently witnessed uncompressed mixed IPC V5 files.
This proof-only interpretation covers signed Int32, BinaryView and Utf8View. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed

open Silmaril.Relational Arrow.MixedFlat
open V2.ByteView.Mixed.File (rows IndexAt BlockAt Framed Ordered)

section

variable {limits : Limits} {input : KBytes} {ix : File.Index input} {rs : List Observed}
  {es : List (Events.Batch (Events.schema ix.footer.fields))}

/-- No present cell can be lost in the typed interpretation. -/
theorem faithful (h : Admitted limits ix rs es) (e : Events.Batch (Events.schema ix.footer.fields))
    (he : e ∈ es) (i : Fin ix.footer.fields.length) :
    Faithful ix.footer.fields[i].kind (e.values i) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.faithful h e he i

/-- Original index, blocks and cumulative admission suffice to obtain aligned events. -/
theorem admitted (w : IndexAt limits.observation.ipc ix) (h : Ordered limits ix rs) :
    ∃ es, Admitted limits ix rs es :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.admitted w h

/-- Recover the actual eager EOS and every original cut, including empty batches. -/
theorem read (h : Admitted limits ix rs es) :
    File.Events.read limits input = .ok ⟨Events.schema ix.footer.fields, ⟨es, .eos⟩⟩ ∧
    es.map (·.rowCount) = rs.map Observed.rowCount :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.read h

/-- After independent whole-file admission only the position check can fail. -/
theorem eager_eq (h : Admitted limits ix rs es) (ns : List Nat) :
    eager limits input ns = .ok ((check (Events.schema ix.footer.fields) ns).map (project es)) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.eager_eq h ns

/-- With an independent index and all original frames, characterize both valid and invalid projections of an admitted source. -/
theorem eager_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b)
    (ns : List Nat) (out : Option Observation) :
    eager limits input ns = .ok out ↔ ∃ rs es, Admitted limits ix rs es ∧
      (check (Events.schema ix.footer.fields) ns).map (project es) = out :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.eager_iff w fr ns out

end

section

variable {fs gs : List Field} {rs ts : List Observed}
  {es : List (Events.Batch (Events.schema fs))} {ds : List (Events.Batch (Events.schema gs))}

/-- Total native height also determines zero-column height. -/
theorem native_height (h : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es) :
    (observe es).rowCount = rows rs :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.native_height h

/-- Each typed column concatenates the exact native values at that ordinal. -/
theorem native_slots (h : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (i : Fin fs.length) : flat es i = nativeSlots fs rs i :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.native_slots h i

/-- Apply to the positional event agreements in two independent admissions.
Ordered fields include duplicate names, nullability and kind even without records.
Only logical values are compared. Native references, padding and cuts stay in the evidence. -/
theorem same_iff (left : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (right : List.Forall₂ (Events.Agrees (Events.schema gs)) ts ds) :
    observe es = observe ds ↔ fs = gs ∧ rows rs = rows ts ∧ nativeSlots fs rs = nativeSlots fs ts :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.same_iff left right

/-- Equal observations have equal logical view bytes by position. Admission
checks visible output per column per batch and physical storage separately.
This equality gives no transfer of per-message or physical limits. -/
theorem visible_eq (left : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (right : List.Forall₂ (Events.Agrees (Events.schema gs)) ts ds) (same : observe es = observe ds) :
    charges fs rs = charges gs ts :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.visible_eq left right same

/-- Equal observations give identical checked projections, including refusal. -/
theorem checked_eq (same : observe es = observe ds) (ns : List Nat) :
    (check (Events.schema fs) ns).map (project es) =
      (check (Events.schema gs) ns).map (project ds) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.checked_eq same ns

variable {sig : Signature} (events : List (Events.Batch sig)) (p : Scan.Projection sig)

/-- Every output column comes from its original position. Even width zero keeps height. -/
theorem projection :
    (project events p).schema = typed p.schema ∧
    (project events p).rowCount = (observe events).rowCount ∧
    ∀ i, (AlignedColumns.ofRows (project events p).rows).values i = flat events (p.index i) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.projection events p

/-- Projection commutes with interpreting and concatenating the events. -/
theorem project_events :
    project events p = observe (events.map p.projectColumns) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.project_events events p

end

section

variable {input : KBytes} {ix : File.Index input} {ipc : Arrow.Limits}

/-- The independent index also admits the full carrier window with the same footer. -/
theorem window_eq (w : IndexAt ipc ix) :
    File.Window.readIndex ipc input 0 input.len = .ok (window w) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.window_eq w

/-- Check all positions and retain their exact order, including repetitions. -/
theorem checked (s : Signature) (ns : List Nat) :
    ((check s ns).isSome ↔ ∀ i ∈ ns, i < s.width) ∧
    ∀ p, check s ns = some p → List.ofFn (fun i => (p.index i).val) = ns :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.checked s ns

variable {limits : Limits} {b : Arrow.FileBlock} {out : Observed} {n : Nat}

/-- Only the selected block needs payload evidence. All its columns are checked
with fresh limits before any projection. -/
theorem selected (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b) (h : BlockAt limits input ix.footer.fields b out)
    (p : Scan.Projection (window w).projectionSchema) :
    ∃ r, (window w).readProjectedAt limits n p = .ok (some r) ∧
      r.rowCount = out.rowCount ∧ r.columns.length = p.width ∧
      ∀ i, r.columns[i.val]? = out.columns[(p.index i).val]? :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.selected w pos h p

/-- A failure anywhere in the selected record propagates for every projection. -/
theorem selected_error (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b) {cause : File.BlockError}
    (bad : File.readRecord limits input ix.footer.fields b = .error cause)
    (p : Scan.Projection (window w).projectionSchema) :
    (window w).readProjectedAt limits n p = .error (.file (.batch n cause)) :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.selected_error w pos bad p

/-- For a present independently framed block, even a zero-column projection
succeeds exactly when the full block admits a native observation. -/
theorem selected_iff (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b)
    (fr : V2.ByteView.Mixed.File.Framed limits input ix.footer.fields b)
    (p : Scan.Projection (window w).projectionSchema) :
    (∃ r, (window w).readProjectedAt limits n p = .ok (some r)) ↔
      ∃ batch, BlockAt limits input ix.footer.fields b batch :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.selected_iff w pos fr p

variable {rs : List Observed} {es : List (Events.Batch (Events.schema ix.footer.fields))}

/-- The keep-all event scan and eager typed projection agree. Every projected
event agrees with the actual full-window lookup, including absent ordinals. -/
theorem projected_scan (w : IndexAt limits.observation.ipc ix)
    (h : Admitted limits ix rs es) (p : Scan.Projection (window w).projectionSchema) :
    let tr : File.Events.Trace (window w).projectionSchema := ⟨es, .eos⟩
    let projected := (tr.scan p (fun _ => some true)).batches
    project es p = observe projected ∧ projected.map (·.rowCount) = rs.map Observed.rowCount ∧
    ∀ n, match projected[n]? with
      | none => (window w).readProjectedAt limits n p = .ok none
      | some event => ∃ r, (window w).readProjectedAt limits n p = .ok (some r) ∧
          Events.Agrees p.schema r event :=
  Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.projected_scan w h p

end

/-- Position checking coincides with the existing window API. -/
theorem check_window {input : KBytes} {ix : File.Index input} {ipc : Arrow.Limits}
    (w : IndexAt ipc ix) (ns : List Nat) :
    check (Events.schema ix.footer.fields) ns = (window w).checkProjection ns := rfl

/-- Eager source errors take priority even for invalid or empty positions. -/
theorem source_error {limits : Limits} {input : KBytes} {cause : File.Events.Error}
    (h : File.Events.read limits input = .error cause) (ns : List Nat) :
    eager limits input ns = .error cause := by
  rw [eager, h]
  rfl

end Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed
