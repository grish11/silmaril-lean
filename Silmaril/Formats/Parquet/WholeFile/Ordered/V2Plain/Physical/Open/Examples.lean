module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Examples
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Defs

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open RecursiveSchema

private theorem unannotated : Physical.Open.UnannotatedSchema mixed := by
  refine ⟨31, fileSpans, 3, 26, rfl, ?_, by decide, rfl, ?_⟩
  · change ThriftCompact.Wire.IndexedFieldsWire .canonical reader.limits 31 0 0 reader.source.toList fileSpans
    rw [slice]
    exact fileIndex
  · change Footer.Wire.StructListWire reader _ 3 26 metadata.schema
    exact ⟨[60], _, footer.drop 26, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rfl (.cons rfl (.cons rfl .nil)), by rw [slice]; rfl, rfl⟩

private theorem policy (b : Bool) : Physical.Open.PlainChunk (chunk b) := by
  cases b <;> exact ⟨by decide, rfl, rfl, by decide⟩

private theorem eligible : Physical.Open.Eligible mixed physicalCaps := by
  refine ⟨unannotated, rfl, by decide, by decide, by decide, ?_, ?_⟩
  · intro g mem
    cases List.mem_singleton.mp mem
    decide +kernel
  · intro g mem c hc
    cases List.mem_singleton.mp mem
    obtain ⟨b, rfl⟩ : ∃ b, c = chunk b := by
      rcases List.mem_cons.mp hc with first | last
      · exact ⟨false, first⟩
      · exact ⟨true, List.mem_singleton.mp last⟩
    refine ⟨policy b, ?_⟩
    intro span fs extent frames
    obtain ⟨s, _, bytes, footer, _⟩ := mixed_snapshot
    have atCol : group.columns[b.toNat]? = some (chunk b) := by cases b <;> rfl
    exact ((bounds bytes footer b).chunk _ _ _ atCol (by rw [footer]; exact extent) (by rw [bytes]; exact frames)).2

/-- The 154-byte fixture opens, compiles, binds and decodes both
physical columns before any projection. No execution premise is needed. -/
theorem mixed_open_groups :
    ∃ opened, Tree.Physical.openFile limits.snapshot source = .ok opened ∧
      opened.schema.schema.fields = Physical.Batch.fields schema ∧
      ∃ input, Tree.Physical.readGroupLeaves opened.schema physicalCaps 0 = .ok input ∧
        input.leaves.map (·.column) = [0, 1] := by
  obtain ⟨opened, check, flat, groups⟩ := Physical.Open.open_groups eligible
  obtain ⟨input, read⟩ := groups 0 (by decide)
  refine ⟨opened, check, flat, input, read, ?_⟩
  rw [input.ordered, (Physical.Batch.flat_layout flat).1]
  rfl

/-- Native readback on actual b,y,b conversion success. Opening and
all carrier checks follow from the fixture's original bytes. -/
theorem mixed_repeated_readback {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot physicalCaps ipc source repeatBinary = .ok bytes) :
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc
      ⟨[.node "b" true .binary [], .node "y" true (.wire .int32) [], .node "b" true .binary []]⟩
      [⟨2, [[none, some (.int32 5), none], [some (.binary []), none, some (.binary [])]]⟩] bytes :=
  Physical.Open.convert_readback eligible written

/-- Zero requested fields still leave two rows and one batch at EOS. -/
theorem mixed_empty_readback {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {bytes : KBytes}
    (written : Tree.Physical.Rows.Events.ToIpc.convert limits.snapshot physicalCaps ipc source
      (fun _ => ⟨0, Fin.elim0⟩) = .ok bytes) :
    Arrow.RecursiveSchema.Binary.Stream.Writer.Readback ipc ⟨[]⟩ [⟨2, [[], []]⟩] bytes :=
  Physical.Open.convert_readback eligible written

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
