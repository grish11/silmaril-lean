module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Examples (limits schema source)

public theorem writer :
    let o : Stream.Limits :=
      ⟨⟨{fields := 1, rows := 3, metadataBytes := 152, bodyBytes := 24, batches := 2}, 6, 6⟩, 512⟩
    let gs := [batch (Examples.batch false), batch (Examples.batch true)]
    let bytes := Stream.wire (fields schema) gs
    convert limits o schema (source false) = .ok bytes ∧ bytes.len = 512 ∧
      Stream.read o bytes = .ok (Stream.expected (fields schema) gs) := by
  let o : Stream.Limits :=
    ⟨⟨{fields := 1, rows := 3, metadataBytes := 152, bodyBytes := 24, batches := 2}, 6, 6⟩, 512⟩
  have caps : Bounds o schema [3, 3] := by
    refine ⟨by decide, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro n mem
      simp at mem
      subst n
      constructor <;> decide +kernel
    · constructor <;> decide +kernel
  obtain ⟨f, bytes, metadata, same, groups⟩ := Examples.original.1
  have counts : cuts f = [3, 3] := by rw [cuts, metadata]; rfl
  have allowed : Bounds o f.schema (cuts f) := by rwa [same, counts]
  obtain ⟨write, read, _, _, _, len, _⟩ := file_readback f allowed
  have mapped : f.groups.map batch = [batch (Examples.batch false), batch (Examples.batch true)] := by
    cases f; cases same
    exact congrArg (List.map (batch (s := schema))) groups
  rw [mapped, same, bytes] at write
  rw [mapped, same] at read
  rw [mapped, same, counts] at len
  exact ⟨write, len.trans (by decide +kernel), read⟩

public theorem message_caps (o : Stream.Limits)
    (short : o.arrow.ipc.metadataBytes < 152 ∨ o.arrow.ipc.bodyBytes < 24) (b : KBytes) :
    convert limits o schema (source false) ≠ .ok b := by
  obtain ⟨f, bytes, metadata, same, _⟩ := Examples.original.1
  intro ok
  rw [← bytes, ← same] at ok
  have caps := ((convert_iff f).mp ok).1
  have counts : cuts f = [3, 3] := by rw [cuts, metadata]; rfl
  rw [same, counts] at caps
  have recCaps := caps.records 3 (by simp)
  have md := recCaps.metadata
  have body := recCaps.body
  change 152 ≤ _ at md
  rw [show bodyBytes schema 3 = 24 by decide +kernel] at body
  omega

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Fixture
