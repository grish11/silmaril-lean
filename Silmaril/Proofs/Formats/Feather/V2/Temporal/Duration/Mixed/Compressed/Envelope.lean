module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Record
import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Zstd.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed

open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.Duration
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed (Codec Limits Expansion expand expanded)
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed
open BodyCompression (LengthPrefix)

variable {limits : Limits} {body : KBytes} {len : Nat}

/-- Invert the native codec, then use its completeness on the same
source tree to identify the exact repacked pieces. -/
private theorem recover {c : Codec} {ds : List Buffer} {parts : List KBytes}
    (h : expand limits c len body ds = .ok parts) :
    len = body.len ∧ BodyCompression.Internal.compactSource 32 body = true ∧
      ∃ n, Expansion limits body ds c parts n := by
  have identify {ps : List KBytes} {n : Nat} (wire : Expansion limits body ds c ps n)
      (extent : len = body.len) (compact : BodyCompression.Internal.compactSource 32 body = true) :
      Expansion limits body ds c parts n := by
    rw [extent] at h
    rw [Except.ok.inj (h.symm.trans (expanded wire compact).1)]
    exact wire
  cases c with
  | lz4 =>
    obtain ⟨_, read, _⟩ := (Date64.Mixed.bind_iff ..).mp h
    obtain ⟨wire, compact⟩ := Inversion.Lz4.expanded ((Date64.Mixed.mapped ..).mp read)
    exact ⟨wire.extent, compact, _, identify (.lz4 (wire.extent ▸ wire)) wire.extent compact⟩
  | zstd =>
    obtain ⟨_, read, _⟩ := (Date64.Mixed.bind_iff ..).mp h
    obtain ⟨extent, wire, compact⟩ := Inversion.Zstd.expanded ((Date64.Mixed.mapped ..).mp read)
    exact ⟨extent, compact, _, identify (.zstd wire) extent compact⟩

variable {sch msg : KBytes} {prior : Nat} {out : Mixed.Result}

public theorem expansion_of_read (w : StoredAt limits sch msg len)
    (h : readRecord limits sch msg body prior = .ok out) :
    len = body.len ∧ BodyCompression.Internal.compactSource 32 body = true ∧
      ∃ parts n, Expansion limits body w.batch.buffers w.codec parts n ∧
        readPacked limits.observation w.fields w.batch parts = .ok out := by
  simp only [Mixed.Compressed.readRecord, codec w, readWith, Mixed.read_schema w.header, metadata w,
    Nat.not_lt.mpr w.physicalLimit, ↓reduceIte, Except.mapError, bind, Except.bind] at h
  cases cap : Body.checkBudget limits.observation w.fields.length (prior + w.batch.rowCount) <;>
    simp only [cap] at h
  · contradiction
  cases read : expand limits w.codec len body w.batch.buffers <;> simp only [read] at h
  · contradiction
  obtain ⟨extent, compact, n, wire⟩ := recover read
  exact ⟨extent, compact, _, n, wire, (Date64.Mixed.mapped ..).mp h⟩

public theorem prefix_of_read (w : StoredAt limits sch msg len) {d : Buffer}
    (mem : d ∈ w.batch.buffers) (h : readRecord limits sch msg body prior = .ok out) :
    ∃ p, LengthPrefix.Wire body d p := by
  obtain ⟨_, _, parts, n, wire, _⟩ := expansion_of_read w h
  generalize w.codec = c at wire
  cases wire with
  | lz4 wire =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (wire.descriptors.symm ▸ mem)
    exact ⟨_, (wire.exact b hb).1.1⟩
  | zstd wire =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (wire.descriptors.symm ▸ mem)
    have e := (wire.exact b hb).1
    cases enc : b.plan.encoding <;> rw [enc] at e
    · exact ⟨.empty, e⟩
    · exact ⟨.literal, e⟩
    · exact ⟨.compressed _, e⟩

public theorem invalid_prefix (w : StoredAt limits sch msg len) {d : Buffer} {word : Nat}
    (mem : d ∈ w.batch.buffers) (nonempty : d.length ≠ 0)
    (raw : body.readLE d.offset 8 = some word) (negative : 2^63 ≤ word) (bad : word ≠ 2^64 - 1) :
    ¬ ∃ y, readRecord limits sch msg body prior = .ok y := by
  rintro ⟨y, h⟩
  obtain ⟨p, wire⟩ := prefix_of_read w mem h
  cases p with
  | empty => exact nonempty wire
  | literal => exact bad (Option.some.inj (raw.symm.trans wire.2))
  | compressed size =>
    have same := Option.some.inj (raw.symm.trans wire.2.2)
    exact Nat.not_lt_of_ge negative (same ▸ wire.2.1)

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed
