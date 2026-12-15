module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Int64
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Arrow.Writer (packBuffers padding)
open Arrow.RecursiveSchema.Batch.Writer (padded)

public theorem extent_eq (n : Nat) :
    extent n = padded ((n + 7) / 8) + 8 * n ∧ extent n % 8 = 0 := by
  have := Arrow.Writer.padding_aligned ((n + 7) / 8)
  unfold extent padded padding at *
  omega

private theorem positions (cs : List Column) (n : Nat) (lens : ∀ c ∈ cs, c.slots.length = n)
    (start i : Nat) (lt : i < cs.length) :
    let bs := (packBuffers start (cs.flatMap Column.pieces)).1
    let base := start + i * extent n
    bs[2 * i]? = some ⟨base, (n + 7) / 8⟩ ∧
      bs[2 * i + 1]? = some ⟨base + padded ((n + 7) / 8), 8 * n⟩ := by
  induction cs generalizing start i with
  | nil => simp at lt
  | cons c cs ih =>
    rw [List.forall_mem_cons] at lens
    let v := (n + 7) / 8
    have next : (packBuffers start ((c :: cs).flatMap Column.pieces)).1 =
        ⟨start, v⟩ :: ⟨start + padded v, 8 * n⟩ ::
          (packBuffers (start + extent n) (cs.flatMap Column.pieces)).1 := by
      simp [Column.pieces, packBuffers, Column.bits, Arrow.Writer.emitWords_length,
        Arrow.Writer.emitBitmap_length, lens.1, extent, padded, v, Nat.add_assoc]
    dsimp only
    rw [next]
    cases i with
    | zero => simp [v]
    | succ i =>
      have tail := ih lens.2 (start + extent n) i (by simpa using lt)
      have base : start + (i + 1) * extent n = start + extent n + i * extent n := by
        rw [Nat.succ_mul]; omega
      rw [base, Nat.mul_succ]
      exact tail

public theorem buffers_at {s : Schema} (g : Scan.Columns s Cell) (i : Fin s.width) :
    let bs := (record g.rowCount (columns g)).metadata.buffers
    let base := i.val * extent g.rowCount
    let v := (g.rowCount + 7) / 8
    bs[2 * i.val]? = some ⟨base, v⟩ ∧ bs[2 * i.val + 1]? = some ⟨base + padded v, 8 * g.rowCount⟩ ∧
      base % 8 = 0 ∧ (base + padded v) % 8 = 0 := by
  have lens : ∀ c ∈ columns g, c.slots.length = g.rowCount := by
    intro c h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact g.length_eq j
  obtain ⟨valid, words⟩ := positions (columns g) g.rowCount lens 0 i.val (by simp [columns, i.isLt])
  simp only [Nat.zero_add] at valid words
  have aligned : (i.val * extent g.rowCount) % 8 = 0 := by rw [Nat.mul_mod, (extent_eq _).2]; simp
  have pad := Arrow.Writer.padding_aligned ((g.rowCount + 7) / 8)
  exact ⟨valid, words, aligned, by unfold padded; omega⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
