module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Double.Ipc
open Parquet.WholeFile.Ordered.V2Double.Examples (limits schema source)
open Parquet.WholeFile.Ordered.V2Double.Examples renaming batch → sourceBatch

public theorem original :
    let o : Output := ⟨{schema.ipc := ⟨152, 32, 1, 3, 2⟩, schema.depth := 1, slots := 3}, 6, 6, 528⟩
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits o schema (source false) = .ok bytes ∧ bytes.len = 528 ∧
      read o bytes = .ok ([⟨"d", true⟩],
        [⟨3, [[some 0x8000000000000000], [none], [some 0x7ff123456789abcd]]⟩,
         ⟨3, [[some 0xfff8fedcba987654], [none], [some 0]]⟩]) := by
  intro o bytes
  have caps : Bounds o schema [3, 3] := by
    refine ⟨?_, by decide, by decide, by decide, by decide +kernel, ?_⟩
    · constructor <;> decide +kernel
    · intro n mem
      have eq : n = 3 := by simpa using mem
      subst n
      constructor <;> decide
  obtain ⟨⟨src, footer, md, framed, grammar, valid, sch, leaves, groups, ordered⟩, rfl, rfl, eq, events⟩ :=
    Parquet.WholeFile.Ordered.V2Double.Examples.original.1
  cases eq
  cases events
  let f : Parquet.WholeFile.Ordered.V2Double.File limits .compatible :=
    ⟨_, footer, _, framed, grammar, valid, schema, leaves, _, ordered⟩
  obtain ⟨written, decoded, _, _, total, _⟩ :=
    Parquet.WholeFile.Ordered.V2Double.Ipc.convert_file f caps
  exact ⟨written, total.trans (show wireSize schema [3, 3] = 528 by decide +kernel), decoded⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Fixture
