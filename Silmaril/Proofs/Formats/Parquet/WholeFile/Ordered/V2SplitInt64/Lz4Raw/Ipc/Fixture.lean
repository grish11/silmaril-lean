module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc
open Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples (output)
open Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples (limits source)
open Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples renaming schema → expected, batch → sourceBatch

private theorem bounds : Bounds output expected [5, 3] := by
  refine ⟨by constructor <;> decide +kernel, by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro n mem
  simp at mem
  rcases mem with rfl | rfl <;> constructor <;> decide

public theorem original (mode : Mode) :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert mode limits output expected (source false) = .ok bytes ∧ bytes.len = 568 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨5, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)],
             [some (.int64 0)], [some (.int64 0)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 560 := by
  intro bytes
  obtain ⟨⟨⟨src, footer, md, framed, grammar, valid, sch, leaves⟩, groups, ordered⟩, rfl, rfl, eq, events⟩ :=
    Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples.original.1
  cases eq
  cases events
  let f : Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.File limits .compatible :=
    ⟨⟨_, footer, _, framed, grammar, valid, expected, leaves⟩, _, ordered⟩
  have admit : f.admitted :=
    ⟨show (source false).length ≤ limits.maxFileBytes by decide +kernel,
     show Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fits limits expected
       Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples.metadata by decide⟩
  have layout : f.toOrigin.LocalLayout :=
    f.layout_iff.mp Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples.original.2.1
  obtain ⟨written, size, t, read, _, fields, _, batches, _, _, end_, _⟩ :=
    convert_file (mode := mode) f admit (fun _ => layout) bounds
  have len : bytes.len = 568 := size.trans (show wireSize expected [5, 3] = 568 by decide +kernel)
  refine ⟨written, len, t, read, ?_, ?_, ?_⟩
  · rw [fields]; rfl
  · rw [batches]; rfl
  · change t.terminal = .eos 2 (bytes.len - 8) at end_
    rw [len] at end_
    exact end_

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Fixture
