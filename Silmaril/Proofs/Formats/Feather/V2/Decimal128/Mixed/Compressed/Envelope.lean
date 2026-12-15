module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Defs
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed.Record
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Record
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Column
import Batteries.Data.List.Lemmas
import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Compressed.Envelope
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.Record

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed

open Temporal
open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Decimal128
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Compressed (Codec Limits Expansion expand expanded)
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed
open BodyCompression (LengthPrefix)

variable {limits : Limits} {body : KBytes} {len : Nat}

variable {sch msg : KBytes} {prior : Nat} {out : Mixed.Result}

public theorem transport (w : StoredAt limits sch msg body.len) {parts : List KBytes} {n : Nat}
    (e : Expansion limits body w.batch.buffers w.codec parts n)
    (compact : BodyCompression.Internal.compactSource 32 body = true)
    (rows : prior + w.batch.rowCount ≤ limits.observation.totalRows)
    (cells : w.fields.length * (prior + w.batch.rowCount) ≤ limits.observation.totalCells) :
    let p := Writer.packBuffers 0 parts
    expand limits w.codec body.len body w.batch.buffers = .ok parts ∧
      p.2.wf = true ∧ p.2.len = n ∧ p.2.len % 8 = 0 ∧ BuffersFit p.2.len 0 p.1 ∧
      Writer.PackedWire p.2.toList 0 parts p.1 ∧
      readRecord limits sch msg body prior = (readPacked limits.observation w.fields w.batch parts).mapError .mixed := by
  obtain ⟨ex, wf, len, windows⟩ := expanded e compact
  refine ⟨ex, wf, len, Writer.packBuffers_aligned 0 parts, Writer.packBuffers_fits parts, windows, ?_⟩
  simp only [Mixed.Compressed.readRecord, codec w, readWith, Mixed.read_schema w.header, metadata w,
    Nat.not_lt.mpr w.physicalLimit, Body.checkBudget, Nat.not_lt.mpr rows, Nat.not_lt.mpr cells,
    ↓reduceIte, ex, Except.mapError, bind, Except.bind]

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
  obtain ⟨extent, compact, n, wire⟩ := Duration.Mixed.Compressed.recover read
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

public theorem short_decimal (w : StoredAt limits sch msg body.len) {parts : List KBytes} {n : Nat}
    (e : Expansion limits body w.batch.buffers w.codec parts n)
    (a : MixedFlat.Assignment w.batch.rowCount (w.fields.map Mixed.Field.layout)
      w.batch.nodes [] (Writer.packBuffers 0 parts).1)
    {i : Nat} {name : String} {params : Parameters} {g : MixedFlat.Group w.batch.rowCount} {bm data : Buffer}
    (field : w.fields[i]? = some ⟨name, .decimal params⟩) (group : a.groups[i]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 16 * w.batch.rowCount) :
    ¬ ∃ y, readRecord limits sch msg body prior = .ok y := by
  rintro ⟨y, h⟩
  obtain ⟨_, compact, ps, _, recovered, read⟩ := expansion_of_read w h
  have eq := Except.ok.inj ((expanded recovered compact).1.symm.trans (expanded e compact).1)
  subst ps
  unfold readPacked at read
  obtain ⟨plan, _, read⟩ := (Date64.Mixed.bind_iff ..).mp read
  obtain ⟨cs, cols, _⟩ := (Date64.Mixed.bind_iff ..).mp read
  have same := Except.ok.inj ((assigned plan.assignment).symm.trans (assigned a))
  rw [same] at cols
  change Time.Mixed.mapGroups Mixed.Field.layout w.fields a (Mixed.readColumn limits.observation.ipc (Writer.packBuffers 0 parts).2) = .ok cs at cols
  rw [Time.Mixed.mapGroups, List.mapM_eq_ok_iff_forall₂] at cols
  obtain ⟨hf, f⟩ := List.getElem?_eq_some_iff.mp field
  obtain ⟨hg, gEq⟩ := List.getElem?_eq_some_iff.mp group
  have hi : i < (w.fields.zip a.groups).zipIdx.length := by simp [hf, hg]
  have one := cols.get hi (cols.length_eq ▸ hi)
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add, f, gEq] at one
  obtain ⟨_, _, xs, buffers, _, len, words, _⟩ := decimal_words one
  cases pair.symm.trans buffers
  exact short.not_ge (len ▸ words.words)

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Compressed
