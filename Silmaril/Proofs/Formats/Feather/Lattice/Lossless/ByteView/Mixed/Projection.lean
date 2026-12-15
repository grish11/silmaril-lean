module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Defs
import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Thms
import Silmaril.Semantics.Relational.Scan.Thms
import Silmaril.Formats.Arrow.MixedFlat.File.Events.Thms
import Silmaril.Formats.Arrow.MixedFlat.File.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Read
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Agreement

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed

open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Feather
open Silmaril.Formats.Arrow.MixedFlat
open Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed
open V2.ByteView.Mixed.File (rows)
open V2.ByteView.Mixed.File (IndexAt BlockAt)

variable {input : KBytes} {ix : File.Index input} {ipc : Arrow.Limits}

private theorem trailer (w : IndexAt ipc ix) :
    Arrow.FileReader.readFooterSpan ipc (input.slice 0 input.len) = .ok (window w).span := by
  let s := input.slice 0 input.len
  have wf := ix.span.source
  have src : s.wf = true := KBytes.wf_slice _ _ _ wf (by simp)
  have len : s.len = input.len := KBytes.len_slice ..
  have bytes : s.toList = input.toList := by
    rw [show s = input.slice 0 input.len from rfl, KBytes.toList_slice _ _ _ wf (by simp),
      List.drop_zero, ← KBytes.length_toList _ wf, List.take_length]
  have word (i n : Nat) (bound : i + n ≤ input.len) : s.read i n = input.read i n := by
    rw [KBytes.read_eq _ _ _ src (len.symm ▸ bound), KBytes.read_eq _ _ _ wf bound, bytes]
  have extent := ix.span.extent
  have start : input.len - 10 - ix.span.length = ix.span.start := by omega
  have positive := ix.span.positive
  have before := w.source.before
  have cap := w.source.original.header.budget
  rw [KBytes.len_slice] at cap
  change Arrow.FileReader.readFooterSpan ipc s = _
  simp (disch := omega) [Arrow.FileReader.readFooterSpan, src, len, word, w.source.leading,
    w.source.trailing, w.source.padding, w.source.lengthWord, Nat.not_le.mpr w.source.signedLength,
    Nat.not_lt.mpr cap, start, ix.span.aligned, ite_eq_right, dite_eq_right, window]

public theorem window_eq (w : IndexAt ipc ix) :
    File.Window.readIndex ipc input 0 input.len = .ok (window w) := by
  obtain ⟨footer, env, schema, eos⟩ := File.readIndex_exact (V2.ByteView.Mixed.File.index_eq w)
  unfold File.Index.schemaMetadata at schema
  have before := w.source.before
  have enough : ¬ 24 > ix.span.start := by omega
  simp [File.Window.readIndex, File.Window.checkBounds, ix.span.source, trailer w, window,
    footer, enough, env, before, schema, ix.fits, eos, bind, Except.bind, Except.mapError,
    pure, Except.pure]

private def pick (n i : Nat) : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none

private theorem picks (n : Nat) (ns : List Nat) :
    (ns.mapM (pick n)).isSome ↔ ∀ i ∈ ns, i < n := by
  induction ns with
  | nil => simp
  | cons i ns ih =>
    rw [List.mapM_cons]
    cases tail : ns.mapM (pick n) <;> by_cases h : i < n <;> simp [pick, h, ← ih, tail]

private theorem positions (n : Nat) (ns : List Nat) (is : List (Fin n))
    (h : ns.mapM (pick n) = some is) : is.map Fin.val = ns := by
  induction ns generalizing is with
  | nil => simpa using h.symm
  | cons i ns ih =>
    rw [List.mapM_cons] at h
    by_cases good : i < n
    · cases tail : ns.mapM (pick n) <;> simp [pick, good, tail] at h
      subst is
      simp [ih _ tail]
    · simp [pick, good] at h

public theorem checked (s : Signature) (ns : List Nat) :
    ((check s ns).isSome ↔ ∀ i ∈ ns, i < s.width) ∧
    ∀ p, check s ns = some p → List.ofFn (fun i => (p.index i).val) = ns := by
  have eq : check s ns = (ns.mapM (pick s.width)).map
      (fun is => Scan.Projection.ofArray is.toArray) := by
    unfold check
    change ((ns.mapM (pick s.width)) >>= _) = _
    cases ns.mapM (pick s.width) <;> rfl
  rw [eq]
  refine ⟨by simpa using picks s.width ns, fun p h => ?_⟩
  obtain ⟨is, good, rfl⟩ := Option.map_eq_some_iff.mp h
  change List.ofFn (fun i : Fin is.length => is[i].val) = ns
  rw [← positions _ _ _ good]
  exact List.ofFn_getElem_eq_map _ _

variable {limits : Limits} {b : Arrow.FileBlock} {out : Observed} {n : Nat}

public theorem selected (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b) (h : BlockAt limits input ix.footer.fields b out)
    (p : Scan.Projection (window w).projectionSchema) :
    ∃ r, (window w).readProjectedAt limits n p = .ok (some r) ∧
      r.rowCount = out.rowCount ∧ r.columns.length = p.width ∧
      ∀ i, r.columns[i.val]? = out.columns[(p.index i).val]? := by
  apply File.Window.Index.readProjectedAt_exact
  simp [File.Window.Index.readAt, window, pos, V2.ByteView.Mixed.File.block_eq w.source.message h,
    Except.mapError]

public theorem selected_error (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b) {cause : File.BlockError}
    (bad : File.readRecord limits input ix.footer.fields b = .error cause)
    (p : Scan.Projection (window w).projectionSchema) :
    (window w).readProjectedAt limits n p = .error (.file (.batch n cause)) := by
  apply File.Window.Index.readProjectedAt_error
  simp [File.Window.Index.readAt, window, pos, bad, Except.mapError]

public theorem selected_iff (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[n]? = some b)
    (fr : V2.ByteView.Mixed.File.Framed limits input ix.footer.fields b)
    (p : Scan.Projection (window w).projectionSchema) :
    (∃ r, (window w).readProjectedAt limits n p = .ok (some r)) ↔
      ∃ batch, BlockAt limits input ix.footer.fields b batch := by
  constructor
  · rintro ⟨r, result⟩
    cases eq : File.readRecord limits input ix.footer.fields b with
    | error cause => rw [selected_error w pos eq p] at result; contradiction
    | ok batch => exact ⟨batch, (V2.ByteView.Mixed.File.block_iff w.source.message fr).mp eq⟩
  · rintro ⟨batch, good⟩
    obtain ⟨r, result, _⟩ := selected w pos good p
    exact ⟨r, result⟩

private theorem scan_batches {sig : Signature} (tr : File.Events.Trace sig) (p : Scan.Projection sig) :
    (tr.scan p (fun _ => some true)).batches = tr.batches.map p.projectColumns := by
  change tr.batches.map _ = _
  apply List.map_congr_left
  intro batch _
  have eqRows : p.scan (fun _ => some true) batch.toRows = p.project batch.toRows := by
    simp [Scan.Projection.scan, Scan.select]
  change AlignedColumns.ofRows (p.scan (fun _ => some true) batch.toRows) = _
  have eq : (p.projectColumns batch).toRows = p.project batch.toRows := p.rowsEquiv_projectColumns batch
  rw [eqRows, ← eq, AlignedColumns.ofRows_toRows]

variable {rs : List Observed} {es : List (Events.Batch (Events.schema ix.footer.fields))}

public theorem projected_scan (w : IndexAt limits.observation.ipc ix)
    (h : Admitted limits ix rs es) (p : Scan.Projection (window w).projectionSchema) :
    let tr : File.Events.Trace (window w).projectionSchema := ⟨es, .eos⟩
    let projected := (tr.scan p (fun _ => some true)).batches
    project es p = observe projected ∧ projected.map (·.rowCount) = rs.map Observed.rowCount ∧
    ∀ n, match projected[n]? with
      | none => (window w).readProjectedAt limits n p = .ok none
      | some event => ∃ r, (window w).readProjectedAt limits n p = .ok (some r) ∧
          Events.Agrees p.schema r event := by
  obtain ⟨success, cuts⟩ := read h
  intro tr projected
  have eq : projected = es.map p.projectColumns := scan_batches tr p
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [eq]
    exact project_events es p
  · rw [eq]
    change (tr.batches.map p.projectColumns).map (·.rowCount) = _
    rw [List.map_map]
    exact cuts
  · change File.Events.read limits input = .ok ⟨(window w).projectionSchema, tr⟩ at success
    obtain ⟨same, agrees⟩ := File.Events.read_projectedAt_scan success (window_eq w) p n
    cases same
    dsimp only at agrees
    unfold projected
    cases atN : (tr.scan p (fun _ => some true)).batches[n]? <;> simpa [atN] using agrees

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed
