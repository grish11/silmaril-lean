module

public import Silmaril.Formats.Feather.V2.Temporal.Time.File.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Index
import Silmaril.Formats.Feather.V2.Temporal.Time.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File

open Silmaril.Formats Silmaril.Formats.Feather.V2.Temporal
open Arrow (ObservationLimits FileBlock EnvelopeWire)
open Silmaril.Formats.Feather.V2.Temporal.Time (Counts Result Valid)
open Silmaril.Formats.Feather.V2.Temporal.Time.File

variable {limits : ObservationLimits} {input : KBytes} {ix : Index} {b : FileBlock}
  {i prior : Nat} {y : Result} (w : IndexAt limits.ipc input ix)

public theorem block_eq (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    readBlock limits input ix prior b = Time.readRecord limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior := by
  obtain ⟨_, align, size, pad, bodyAlign, inside⟩ := w.fits.block_range mem
  have header := (Arrow.readEnvelope_iff _ _ _ _ w.span.source).mpr env
  have extent := w.span.extent
  have raw := (Arrow.readBody_iff limits.ipc input (b.offset + b.metadataLength)
    b.bodyLength (Arrow.DateFile.bodySlice input b)).mpr
    ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
  have length : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp only [readBlock, header, length, raw, Time.readRecord, Time.schema_iff.mpr w.message,
    ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind]
  rfl

include w in
public theorem block_iff (mem : b ∈ ix.blocks) :
    readBlock limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input ix.field.unit b y.ticks ∧
      Budget limits (prior + y.ticks.length) ∧ Valid ix.field.unit y.ticks := by
  rcases y with ⟨f, xs⟩
  constructor
  · intro read
    obtain ⟨env, prefixRead, h⟩ := bind_ok read
    cases env <;> try contradiction
    rename_i size
    dsimp only at h
    by_cases length : 8 + size ≠ b.metadataLength
    · rw [ite_eq_left length] at h; contradiction
    rw [ite_eq_right length] at h
    obtain ⟨_, bodyRead, _⟩ := bind_ok h
    have cap := ((Arrow.readBody_iff ..).mp (unwrap bodyRead)).2.2.1
    have env := (Arrow.readEnvelope_iff _ _ _ _ w.span.source).mp (unwrap prefixRead)
    rw [show size = b.metadataLength - 8 by omega] at env
    rw [block_eq w mem env cap] at read
    obtain ⟨s, r, rows, cells, v⟩ := Time.read_iff.mp read
    have same := Except.ok.inj ((Time.schema_iff.mpr s).symm.trans (Time.schema_iff.mpr w.message))
    subst f
    exact ⟨rfl, ⟨env, r⟩, ⟨rows, cells⟩, v⟩
  · rintro ⟨rfl, ⟨env, ⟨r⟩⟩, ⟨rows, cells⟩, v⟩
    have cap := r.payload.size
    rw [Arrow.DateFile.bodySlice, KBytes.len_slice] at cap
    rw [block_eq w mem env cap]
    exact Time.read_iff.mpr ⟨w.message, ⟨r⟩, rows, cells, v⟩

include w in
public theorem absent_iff :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index_iff.mpr ⟨w⟩, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b => cases h : readBlock limits input ix 0 b <;> simp [Option.mapM, h, Except.mapError]

include w in
public theorem indexed_iff (pos : ix.blocks[i]? = some b) :
    readAt limits input i = .ok (some y) ↔
      y.field = ix.field ∧ BlockAt limits.ipc input ix.field.unit b y.ticks ∧
      Budget limits y.ticks.length ∧ Valid ix.field.unit y.ticks := by
  have one := block_iff (prior := 0) (y := y) w (List.mem_of_getElem? pos)
  rw [Nat.zero_add] at one
  rw [← one]
  cases h : readBlock limits input ix 0 b <;>
    simp [readAt, index_iff.mpr ⟨w⟩, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

include w in
private theorem blocks {blocks : List FileBlock} (sub : blocks ⊆ ix.blocks)
    (start : Budget limits prior) (bs : List Counts) :
    readBlocks limits input ix i prior blocks = .ok bs ↔
      List.Forall₂ (BlockAt limits.ipc input ix.field.unit) blocks bs ∧
      Budget limits (prior + total bs) ∧ ∀ xs ∈ bs, Valid ix.field.unit xs := by
  induction blocks generalizing prior i bs with
  | nil => cases bs <;> simp [readBlocks, total, start]
  | cons b more ih =>
    have mem := sub List.mem_cons_self
    have rest : more ⊆ ix.blocks := fun _ h => sub (List.mem_cons_of_mem _ h)
    have count (xs : Counts) (tail : List Counts) :
        prior + total (xs :: tail) = prior + xs.length + total tail := by
      simp [total, Nat.add_assoc]
    constructor
    · intro h
      obtain ⟨r, head, h⟩ := bind_ok h
      obtain ⟨tail, next, h⟩ := bind_ok h
      cases Except.ok.inj h
      obtain ⟨_, wire, cap, valid⟩ := (block_iff w mem).mp (unwrap head)
      obtain ⟨rs, budget, vs⟩ := (ih rest cap tail).mp next
      rw [count, List.forall_mem_cons]
      exact ⟨.cons wire rs, budget, valid, vs⟩
    · rintro ⟨rs, budget, vs⟩
      cases rs with
      | @cons _ xs _ tail wire rs =>
        rw [count] at budget
        rw [List.forall_mem_cons] at vs
        have le := Nat.le_add_right (prior + xs.length) (total tail)
        have cap : Budget limits (prior + xs.length) := ⟨le.trans budget.1, le.trans budget.2⟩
        have first := (block_iff (y := ⟨ix.field, xs⟩) w mem).mpr ⟨rfl, wire, cap, vs.1⟩
        have next := (ih (i := i + 1) rest cap tail).mpr ⟨rs, budget, vs.2⟩
        simp [readBlocks, first, next, Except.mapError, bind, Except.bind, pure, Except.pure]

include w in
public theorem whole_iff (out : Table) :
    read limits input = .ok out ↔
      out.field = ix.field ∧ Records limits.ipc input ix out.batches ∧
      Budget limits (total out.batches) ∧ ∀ xs ∈ out.batches, Valid ix.field.unit xs := by
  have all := blocks (i := 0) (prior := 0) w (fun _ h => h) (by simp [Budget]) out.batches
  rw [Nat.zero_add] at all
  rw [Time.File.read, index_iff.mpr ⟨w⟩]
  change (readBlocks limits input ix 0 0 ix.blocks >>= fun bs => Except.ok (Table.mk ix.field bs)) =
    .ok out ↔ _
  constructor
  · intro h
    obtain ⟨bs, read, eq⟩ := bind_ok h
    cases Except.ok.inj eq
    exact ⟨rfl, all.mp read⟩
  · rintro ⟨field, rest⟩
    rw [all.mpr rest, ← field]
    rfl

public theorem read_iff (out : Table) :
    read limits input = .ok out ↔
      ∃ ix, Nonempty (IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
        Records limits.ipc input ix out.batches ∧ Budget limits (total out.batches) ∧
        ∀ xs ∈ out.batches, Valid ix.field.unit xs := by
  constructor
  · intro h
    obtain ⟨ix, index, _⟩ := bind_ok h
    obtain ⟨w⟩ := index_iff.mp index
    exact ⟨ix, ⟨w⟩, (whole_iff w out).mp h⟩
  · rintro ⟨ix, ⟨w⟩, rest⟩
    exact (whole_iff w out).mpr rest

public theorem indexed_index {result : Option Result} (h : readAt limits input i = .ok result) :
    ∃ ix, Nonempty (IndexAt limits.ipc input ix) := by
  obtain ⟨ix, index, _⟩ := bind_ok h
  exact ⟨ix, index_iff.mp index⟩

private theorem batch_le {xs : Counts} {bs : List Counts} (h : xs ∈ bs) : xs.length ≤ total bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    change xs.length ≤ b.length + total bs
    rcases List.mem_cons.mp h with rfl | rest
    · omega
    · have := ih rest; omega

public theorem read_indexed {out : Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok (out.batches[i]?.map (Result.mk out.field)) := by
  obtain ⟨ix, ⟨w⟩, eq, rs, budget, valid⟩ := (read_iff out).mp h
  unfold Records at rs
  have len := rs.length_eq
  by_cases hi : i < ix.blocks.length
  · have hj : i < out.batches.length := hi.trans_eq len
    have mem := List.getElem_mem hj
    have le := batch_le mem
    rw [List.getElem?_eq_getElem hj, Option.map_some]
    exact (indexed_iff w (List.getElem?_eq_getElem hi)).mpr
      ⟨eq, rs.get hi hj, ⟨le.trans budget.1, le.trans budget.2⟩, valid _ mem⟩
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i), Option.map_none]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File
