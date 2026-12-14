module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Items
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Compile
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Bind
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Group

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open Silmaril.Relational RecursiveSchema

variable {limits : Int32ByteArrayGroup.Limits} {file : File limits} {snapshot : Snapshot.Checked}
  {opened : Tree.Physical.Source limits.snapshot file.bytes} {group : Nat} {g : Footer.RowGroup}
  {caps : Tree.Physical.Limits}

/-- The independent typed footer enters the strict branch of recursive
snapshot admission. No annotation or page policy is needed here. -/
theorem snapshot_complete (file : File limits) :
    ∃ s, Snapshot.checkRecursive limits.snapshot file.bytes = .ok s ∧
      s.bytes = file.bytes ∧ s.footer = file.footer ∧ s.metadata = file.metadata :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.snapshot_complete file

/-- Raw schema indexing consumes the original footer and supplies one
unannotated item per typed element. -/
theorem readItems_complete {s : Snapshot.Checked}
    (bytes : s.bytes = file.bytes) (span : s.footer = file.footer) (plain : UnannotatedSchema file) :
    ∃ container raw, Footer.NestedLeaf.readItems limits.snapshot.footer s = .ok (container, raw) ∧
      raw.length = file.metadata.schema.length ∧
      ∀ item ∈ raw, item.fields.all (fun f => f.id != 6 && f.id != 10) = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.readItems_complete bytes span plain

/-- The physical compiler returns exactly the root’s ordered flat fields. -/
theorem compile_complete (bytes : snapshot.bytes = file.bytes) (span : snapshot.footer = file.footer)
    (md : snapshot.metadata = file.metadata) (plain : UnannotatedSchema file) :
    ∃ compiled, Tree.Physical.compile limits.snapshot snapshot = .ok compiled ∧
      compiled.schema.fields = Physical.Batch.fields file.schema :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.compile_complete bytes span md plain

/-- Open and compile the original file without assuming either step succeeds. -/
theorem openFile_complete (plain : UnannotatedSchema file) :
    ∃ opened, Tree.Physical.openFile limits.snapshot file.bytes = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields file.schema :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.openFile_complete plain

/-- Bind an original footer column using the actual physical dispatcher.
The slot witness supplies the codec, counts and span. -/
theorem bindLeaf_complete (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema)
    (atGroup : file.metadata.rowGroups[group]? = some g) (i : Fin file.schema.width)
    (plain : ∀ c, g.columns[i.val]? = some c → PlainChunk c) :
    ∃ bound, Tree.Physical.bindLeaf opened.schema group i.val = .ok bound ∧
      Physical.Matches bound.leaf (file.schema.kind i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.bindLeaf_complete flat atGroup i plain

/-- Recover the column bounds used by the ordered batch theorem. -/
theorem columnBounds (eligible : Eligible file caps) (opened : Tree.Physical.Source limits.snapshot file.bytes)
    (g : Footer.RowGroup) (mem : g ∈ file.metadata.rowGroups) (i : Fin file.schema.width) :
    Physical.ColumnBounds limits caps opened.snapshot g i.val :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.columnBounds eligible opened g mem i

/-- Admit the group and complete both passes over every physical leaf. -/
theorem readGroupLeaves_complete (eligible : Eligible file caps)
    (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema) (n : Nat) (hn : n < file.groups.length) :
    ∃ input, Tree.Physical.readGroupLeaves opened.schema caps n = .ok input :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.readGroupLeaves_complete eligible flat n hn

/-- Read every original group through physical leaf decoding. The returned
inputs carry checked observations in footer order, before row assembly. -/
theorem open_groups (eligible : Eligible file caps) :
    ∃ opened, Tree.Physical.openFile limits.snapshot file.bytes = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields file.schema ∧
      ∀ n < file.groups.length, ∃ input, Tree.Physical.readGroupLeaves opened.schema caps n = .ok input :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.open_groups eligible

/-- Only the row join on the reached leaf inputs remains a source premise.
The result preserves both success and refusal by the native Binary writer. -/
theorem convert_eq_of_join (eligible : Eligible file caps)
    (join : ∀ source : Tree.Physical.Source limits.snapshot file.bytes,
      Tree.Physical.openFile limits.snapshot file.bytes = .ok source → ∀ n < file.groups.length,
      ∀ input, Tree.Physical.readGroupLeaves source.schema caps n = .ok input →
        ∃ rows, Tree.Rows.joinFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths source.schema)
          caps.rows.maxSlots limits.snapshot.maxSchemaDepth source.schema.schema.fields
          input.admission.value.numRows.toNat (Tree.Physical.Rows.tapes input) = .ok rows)
    (selection : (s : Tree.Physical.Rows.Events.Signature) → Scan.Projection s)
    (ipc : Arrow.RecursiveSchema.Binary.Stream.Limits) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot caps ipc file.bytes selection =
      (Arrow.RecursiveSchema.Binary.Stream.Writer.emit ipc (Binary.schema q) (file.groups.map (Binary.batch q))).mapError
        Tree.Physical.Rows.Events.ToIpc.Error.writer :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.convert_eq_of_join eligible join selection ipc

/-- Actual conversion success gives strict native readback of the independent
batches in footer order through EOS, without separate open or join premises. -/
theorem convert_readback (eligible : Eligible file caps)
    {selection : (s : Tree.Physical.Rows.Events.Signature) → Scan.Projection s}
    {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot caps ipc file.bytes selection = .ok bytes) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc (Binary.schema q) (file.groups.map (Binary.batch q)) bytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.convert_readback eligible written

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
