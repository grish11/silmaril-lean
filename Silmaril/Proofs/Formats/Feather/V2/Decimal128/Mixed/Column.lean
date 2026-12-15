module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Record
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed

open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Temporal Temporal
open Silmaril.Formats.Arrow hiding Field Column Error
open Silmaril.Formats.Feather.V2.Decimal128.Mixed

variable {ipc : Limits} {body : KBytes} {rows : Nat} {g : MixedFlat.Group rows}

public theorem column_iff {f : Field} {x : Raw}
    (w : Physical body g f x) (layout : g.field = f.layout)
    (ordered : BuffersFit body.len 0 g.buffers)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ ipc.bodyBytes)
    (width : 0 < ipc.fields) (cap : rows ≤ ipc.rows) (i : Nat) (c : Column) :
    readColumn ipc body i f g = .ok c ↔ Observes x c := by
  cases w with
  | @decimal name params xs bm data pair node words =>
    have len : xs.length = rows := by simpa [node] using g.rowsExact
    have bits : ¬ (bm.length ≠ 0 ∧ 8 * bm.length < xs.length) := by have := words.bits; omega
    have reads := Decimal128.slots.mpr words.slots
    rw [pair] at ordered
    have read : Decimal128.readBody ipc ⟨rows, [g.node], g.buffers⟩ body = .ok xs := by
      simp [Decimal128.readBody, Nat.not_lt.mpr size, Nat.not_lt.mpr cap, wf, align, node,
        pair, ordered, bits, Nat.not_lt.mpr words.words, reads, bind, Except.bind, pure, Except.pure]
      exact len
    simp only [readColumn, read, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl; exact .decimal
    · intro h; cases h; rfl
  | other w =>
    rw [readColumn, Date64.Mixed.bind_iff]
    simp only [Date64.Mixed.mapped, Duration.Mixed.column_iff w layout ordered wf align size width cap,
      pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, obs, rfl⟩; exact .other obs
    · intro h; cases h with | other obs => exact ⟨_, obs, rfl⟩

/-- Recover the Decimal128 group even without physical witnesses for the
other columns. No synthetic single-field metadata is needed. -/
public theorem decimal_words {name : String} {params : Decimal128.Parameters} {i : Nat} {c : Column}
    (h : readColumn ipc body i ⟨name, .decimal params⟩ g = .ok c) :
    ∃ bm data xs, g.buffers = [bm, data] ∧ g.node = ⟨xs.length, xs.countP Option.isNone⟩ ∧
      xs.length = rows ∧ WordsAt body bm data xs ∧ c = .decimal params xs := by
  rw [readColumn, Date64.Mixed.bind_iff] at h
  simp only [Date64.Mixed.mapped, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨xs, h, rfl⟩ := h
  unfold Decimal128.readBody at h
  obtain ⟨_, h⟩ := guarded h
  obtain ⟨_, h⟩ := guarded h
  obtain ⟨_, h⟩ := guarded h
  obtain ⟨_, h⟩ := guarded h
  dsimp only at h
  split at h <;> try contradiction
  rename_i bm data pair
  obtain ⟨_, h⟩ := guarded h
  obtain ⟨bits, h⟩ := guarded h
  obtain ⟨words, h⟩ := guarded h
  obtain ⟨ys, read, h⟩ := (Date64.Mixed.bind_iff ..).mp h
  obtain ⟨count, h⟩ := guarded h
  cases Except.ok.inj h
  have wire := Decimal128.slots.mp read
  have len : g.node.length = xs.length := by simpa using wire.length_eq
  rw [len] at wire
  have node : g.node = ⟨xs.length, xs.countP Option.isNone⟩ := by
    rw [← len, not_not.mp count]
  exact ⟨bm, data, xs, pair, node, len.symm.trans g.rowsExact, ⟨by omega, by omega, wire⟩, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed
