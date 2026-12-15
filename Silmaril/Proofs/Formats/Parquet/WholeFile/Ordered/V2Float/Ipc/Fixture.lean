module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2Float.Ipc
open Parquet.WholeFile.Ordered.V2Float.Examples (limits schema source)
open Parquet.WholeFile.Ordered.V2Float.Examples renaming batch → sourceBatch

public theorem original :
    let o : Output := ⟨⟨⟨152, 24, 1, 3, 2⟩, 6, 6⟩, 512⟩
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits o schema (source false) = .ok bytes ∧ bytes.len = 512 ∧
      read o bytes = .ok ([⟨"f", true⟩],
        [⟨3, [[some 0x80000000], [none], [some 0x7fc12345]]⟩,
         ⟨3, [[some 0xffc54321], [none], [some 0]]⟩]) := by
  intro o bytes
  have caps : Bounds o schema [3, 3] := by
    refine ⟨?_, by decide, by decide, by decide, by decide +kernel, ?_⟩
    · constructor <;> decide +kernel
    · intro n mem
      have eq : n = 3 := by simpa using mem
      subst n
      constructor <;> decide
  obtain ⟨written, decoded, _, _, total, _⟩ :=
    Parquet.WholeFile.Ordered.V2Float.Ipc.convert_file V2Float.Fixture.writer caps
  exact ⟨written, total.trans (show wireSize schema [3, 3] = 512 by decide +kernel), decoded⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Fixture
