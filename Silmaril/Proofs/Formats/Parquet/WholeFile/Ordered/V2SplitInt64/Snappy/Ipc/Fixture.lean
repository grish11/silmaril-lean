module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc
open Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples
open Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples (limits source)
open Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples renaming schema → expected, batch → sourceBatch

private theorem bounds : Bounds output expected [5, 3] := by
  refine ⟨by constructor <;> decide +kernel, by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro n mem
  simp at mem
  rcases mem with rfl | rfl <;> constructor <;> decide

public theorem original :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 568 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨5, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)],
             [some (.int64 0)], [some (.int64 0)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 560 := by
  intro bytes
  obtain ⟨⟨src, footer, md, framed, grammar, valid, sch, leaves, groups, ordered⟩, rfl, rfl, eq, events⟩ :=
    Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples.original.1
  cases eq
  cases events
  let f : Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.File limits .compatible :=
    ⟨_, footer, _, framed, grammar, valid, expected, leaves, _, ordered⟩
  have admit : f.admitted :=
    ⟨show (source false).length ≤ limits.maxFileBytes by decide +kernel,
     show Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Fits limits expected
       Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples.metadata by decide⟩
  obtain ⟨written, size, t, read, _, fields, _, batches, _, _, end_, _⟩ :=
    convert_file f admit bounds
  have len : bytes.len = 568 := size.trans (show wireSize expected [5, 3] = 568 by decide +kernel)
  refine ⟨written, len, t, read, ?_, ?_, ?_⟩
  · rw [fields]; rfl
  · rw [batches]; rfl
  · change t.terminal = .eos 2 (bytes.len - 8) at end_
    rw [len] at end_
    exact end_

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Fixture
