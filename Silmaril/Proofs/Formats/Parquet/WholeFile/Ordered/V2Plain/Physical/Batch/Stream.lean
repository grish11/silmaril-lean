module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Schema
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Group
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
open RecursiveSchema
open Tree.Physical.Rows.Events (Signature Trace eraseBatch projectObservation readProjected readProjected_wire)
open Tree.Physical.Rows.Events.ToIpc (ipcObservation convert)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor)

variable {limits : Int32ByteArrayGroup.Limits} {caps : Tree.Physical.Limits}
  {file : File limits} {opened : Tree.Physical.Source limits.snapshot file.bytes}
  {selection : (source : Signature) → Scan.Projection source}

/-- The recursive and strict opens parse the same footer. The cache
need only implement the original positional lookup. -/
public theorem snapshot_exact (opened : Tree.Physical.Source limits.snapshot file.bytes) :
    opened.snapshot.bytes = file.bytes ∧ opened.snapshot.footer = file.footer ∧
      opened.snapshot.groupCount = file.groups.length ∧
      ∀ n, opened.snapshot.groupAt n = file.metadata.rowGroups[n]? := by
  obtain ⟨parsed, bytes, count, lookup, _⟩ := Snapshot.checkRecursive_exact opened.original
  obtain ⟨_, checked, _, footer, metadata⟩ :=
    Snapshot.check_flat_typed_wire (Failure := Unit) file.framed file.wire file.validated
  have strict := Snapshot.check_footer checked
  rw [footer, metadata] at strict
  obtain ⟨span, md⟩ := Prod.mk.inj (Except.ok.inj (parsed.symm.trans strict))
  rw [md] at count lookup
  exact ⟨bytes, span, count.trans file.ordered.length_eq, lookup⟩

private theorem inputs_at_eos
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    {events : Σ s : Signature, Trace s}
    (completed : Tree.Physical.Rows.Events.ToIpc.Completed limits.snapshot caps file.bytes selection events) :
    let q := request (selection (signature file.schema))
    schemaOfFor events.1 = Binary.schema q ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = file.groups.map (Binary.batch q) := by
  obtain ⟨actual, source, trace, check, wire, selected, _, batches, terminal⟩ := completed.selected.original
  cases Except.ok.inj (admitted.symm.trans check)
  have sig := source_signature flat wire.logical.fieldsExact
  subst source
  let p := selection (signature file.schema)
  obtain ⟨bytes, footer, count, lookup⟩ := snapshot_exact opened
  have length : trace.batches.length = opened.snapshot.groupCount := by
    simpa [Tree.Physical.Rows.Events.sourceOf] using
      wire.logical.completed.eos_length (terminal.symm.trans completed.terminal)
  have groups := wire.groups
  rw [length, show (List.range opened.snapshot.groupCount).take opened.snapshot.groupCount =
    List.range opened.snapshot.groupCount by simp] at groups
  refine ⟨by rw [selected]; exact schema_eq p, ?_⟩
  rw [← List.map_map, batches]
  apply List.ext_getElem (by simp [length, count])
  intro n left right
  have hn : n < file.groups.length := by simpa using right
  have hg : n < file.metadata.rowGroups.length := file.ordered.length_eq.symm ▸ hn
  have order := groups.get (i := n) (by simp [count, hn]) (by simp [length, count, hn])
  simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map] at order
  obtain ⟨result, _, obs⟩ := order
  have pages : Group limits opened.snapshot.bytes opened.snapshot.footer.start file.schema
      file.metadata.rowGroups[n] file.groups[n] := by
    rw [bytes, footer]
    exact file.ordered.get hg hn
  have h := projected_batch result p flat (by rw [lookup, List.getElem?_eq_getElem hg])
    pages (bounds _ (List.getElem_mem hg))
  simpa only [List.getElem_map, ← obs] using h

private theorem prefix_eos {O G F E : Type} {read : G → Except F O} {report : G → F → E}
    {order : List G} {out : List O} {terminal : Arrow.Events.Termination E}
    (h : Reader.Recursive.Prefix read report order out terminal)
    (ok : ∀ n ∈ order, ∃ o, read n = .ok o) : terminal = .eos := by
  induction h with
  | eos => rfl
  | failed error =>
    obtain ⟨_, good⟩ := ok _ List.mem_cons_self
    rw [error] at good
    contradiction
  | more _ _ ih => exact ih (fun n mem => ok n (List.mem_cons_of_mem _ mem))

public theorem writer_inputs
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    (checked : ∀ n < file.groups.length,
      ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result)
    (selection : (source : Signature) → Scan.Projection source) :
    let q := request (selection (signature file.schema))
    ∃ events, readProjected limits.snapshot caps file.bytes selection = .ok events ∧
      events.2.termination = .eos ∧ schemaOfFor events.1 = Binary.schema q ∧
      events.2.batches.map (ipcObservation ∘ eraseBatch) = file.groups.map (Binary.batch q) := by
  have success : ∃ events, readProjected limits.snapshot caps file.bytes selection = .ok events := by
    simp only [readProjected, Tree.Physical.Rows.Events.read, admitted, Tree.Physical.Rows.Events.readSource,
      Reader.Recursive.GroupsFor.events, Reader.readAll_opened, Arrow.RecursiveSchema.Stream.Events.project, Except.map]
    exact ⟨_, rfl⟩
  obtain ⟨events, read⟩ := success
  have projected := readProjected_wire read
  have eos : events.2.termination = .eos := by
    obtain ⟨actual, _, _, check, wire, _, _, _, terminal⟩ := projected.original
    cases Except.ok.inj (admitted.symm.trans check)
    rw [terminal]
    apply prefix_eos wire.logical.completed
    intro n mem
    have hn : n < file.groups.length := by
      simpa [Tree.Physical.Rows.Events.sourceOf, (snapshot_exact opened).2.2.1] using mem
    obtain ⟨result, accepted⟩ := checked n hn
    exact ⟨result.observation, by
      simp [Tree.Physical.Rows.Events.sourceOf, Tree.Physical.Rows.readGroup, accepted, Except.map]⟩
  exact ⟨events, read, eos, inputs_at_eos admitted flat bounds ⟨projected, eos⟩⟩

public theorem convert_eq
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    (checked : ∀ n < file.groups.length,
      ∃ result, Tree.Physical.Rows.readGroupChecked opened.schema caps n = .ok result)
    (selection : (source : Signature) → Scan.Projection source) (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    let q := request (selection (signature file.schema))
    convert limits.snapshot caps ipc file.bytes selection =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Binary.schema q) (file.groups.map (Binary.batch q))).mapError
        Tree.Physical.Rows.Events.ToIpc.Error.writer := by
  obtain ⟨⟨src, trace⟩, read, eos, schema, batches⟩ := writer_inputs admitted flat bounds checked selection
  change trace.termination = .eos at eos
  simp only [convert, read, eos, schema, batches]

public theorem convert_readback
    (admitted : Tree.Physical.openFile limits.snapshot file.bytes = .ok opened)
    (flat : opened.schema.schema.fields = fields file.schema)
    (bounds : ∀ g ∈ file.metadata.rowGroups, ∀ i : Fin file.schema.width,
      Physical.ColumnBounds limits caps opened.snapshot g i.val)
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : convert limits.snapshot caps ipc file.bytes selection = .ok bytes) :
    let q := request (selection (signature file.schema))
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc (Binary.schema q) (file.groups.map (Binary.batch q)) bytes := by
  obtain ⟨_, _, completed, result⟩ := (Tree.Physical.Rows.Events.ToIpc.convert_readback written).original
  obtain ⟨schema, batches⟩ := inputs_at_eos admitted flat bounds completed
  rwa [schema, batches] at result

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch
