module

public import Silmaril.Formats.Feather.V2.Decimal128.File.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Index
import Silmaril.Formats.Feather.V2.Decimal128.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.File

open Silmaril.Formats Silmaril.Formats.Feather.V2
open Arrow (ObservationLimits FileBlock EnvelopeWire)
open Silmaril.Formats.Feather.V2.Decimal128 (Coefficients Result)
open Silmaril.Formats.Feather.V2.Decimal128.File

variable {limits : ObservationLimits} {input : KBytes} {ix : Index} {b : FileBlock}
  {i prior : Nat} {y : Result} (w : IndexAt limits.ipc input ix)

public theorem block_eq (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    readBlock limits input ix prior b = Decimal128.readRecord limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior := by
  obtain ⟨_, align, size, pad, bodyAlign, inside⟩ := w.fits.block_range mem
  have header := (Arrow.readEnvelope_iff _ _ _ _ w.span.source).mpr env
  have extent := w.span.extent
  have raw := (Arrow.readBody_iff limits.ipc input (b.offset + b.metadataLength)
    b.bodyLength (Arrow.DateFile.bodySlice input b)).mpr
    ⟨by omega, bodyAlign, cap, inside.trans (by omega), rfl⟩
  have length : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp only [readBlock, header, length, raw, Decimal128.readRecord, Decimal128.schema_iff.mpr w.message,
    ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind]
  rfl

include w in
public theorem block_iff (mem : b ∈ ix.blocks) :
    readBlock limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits (prior + y.coefficients.length) := by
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
    have cap := ((Arrow.readBody_iff ..).mp bodyRead).2.2.1
    have env := (Arrow.readEnvelope_iff _ _ _ _ w.span.source).mp prefixRead
    rw [show size = b.metadataLength - 8 by omega] at env
    rw [block_eq w mem env cap] at read
    obtain ⟨s, ⟨r⟩, cap⟩ := Decimal128.read_iff.mp read
    have same := Except.ok.inj ((Decimal128.schema_iff.mpr s).symm.trans (Decimal128.schema_iff.mpr w.message))
    subst f
    exact ⟨rfl, ⟨env, ⟨r⟩⟩, cap⟩
  · rintro ⟨rfl, ⟨env, ⟨r⟩⟩, budget⟩
    have cap := r.size
    rw [Arrow.DateFile.bodySlice, KBytes.len_slice] at cap
    rw [block_eq w mem env cap]
    exact Decimal128.read_iff.mpr ⟨w.message, ⟨r⟩, budget⟩

include w in
private theorem within : 1 ≤ ix.field.params.precision.toInt ∧ ix.field.params.precision.toInt ≤ 38 := by
  have h := w.footer.schema.field
  have eq := (Decimal128.parameters_exact h).1
  have cap := h.params.2.1
  omega

public theorem checked_eq (mem : b ∈ ix.blocks)
    (env : Arrow.EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    visit .checked limits input ix prior b = Decimal128.readChecked limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior := by
  simp only [visit, block_eq w mem env cap, within w, and_self, not_true_eq_false, ↓reduceIte, Decimal128.readChecked]

variable {mode : Mode}

include w in
public theorem visit_iff (mem : b ∈ ix.blocks) :
    visit mode limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits (prior + y.coefficients.length) ∧ mode.Accepts ix.field y.coefficients := by
  have phys := block_iff (prior := prior) (y := y) w mem
  cases mode with
  | physical =>
    simp only [Mode.Accepts, and_true, ← phys, visit]
    cases readBlock limits input ix prior b <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure]
  | checked =>
    constructor
    · intro h
      obtain ⟨r, read, check⟩ := bind_ok h
      obtain ⟨eq, ⟨env, ⟨rec⟩⟩, _⟩ := (block_iff w mem).mp (unwrap read)
      have cap := rec.size
      rw [Arrow.DateFile.bodySlice, KBytes.len_slice] at cap
      rw [checked_eq w mem env cap] at h
      obtain ⟨schema, slots, rows, cells, fits⟩ := Decimal128.checked_iff.mp h
      have same := Except.ok.inj ((Decimal128.schema_iff.mpr schema).symm.trans (Decimal128.schema_iff.mpr w.message))
      exact ⟨same, ⟨env, slots⟩, ⟨rows, cells⟩, same ▸ fits⟩
    · rintro ⟨eq, ⟨env, ⟨rec⟩⟩, budget, fits⟩
      have cap := rec.size
      rw [Arrow.DateFile.bodySlice, KBytes.len_slice] at cap
      rw [checked_eq w mem env cap]
      exact Decimal128.checked_iff.mpr ⟨eq.symm ▸ w.message, ⟨rec⟩, budget.1, budget.2, eq.symm ▸ fits⟩

include w in
public theorem absent_iff :
    readAt mode limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index_iff.mpr ⟨w⟩, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b => cases h : visit mode limits input ix 0 b <;> simp [Option.mapM, h, Except.mapError]

include w in
public theorem indexed_iff (pos : ix.blocks[i]? = some b) :
    readAt mode limits input i = .ok (some y) ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits y.coefficients.length ∧ mode.Accepts ix.field y.coefficients := by
  have one := visit_iff (mode := mode) (prior := 0) (y := y) w (List.mem_of_getElem? pos)
  rw [Nat.zero_add] at one
  rw [← one]
  cases h : visit mode limits input ix 0 b <;>
    simp [readAt, index_iff.mpr ⟨w⟩, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

include w in
private theorem blocks {blocks : List FileBlock} (sub : blocks ⊆ ix.blocks)
    (start : Budget limits prior) (bs : List Coefficients) :
    readBlocks mode limits input ix i prior blocks = .ok bs ↔
      List.Forall₂ (BlockAt limits.ipc input) blocks bs ∧
      Budget limits (prior + total bs) ∧ ∀ xs ∈ bs, mode.Accepts ix.field xs := by
  induction blocks generalizing prior i bs with
  | nil => cases bs <;> simp [readBlocks, total, start]
  | cons b more ih =>
    have mem := sub List.mem_cons_self
    have rest : more ⊆ ix.blocks := fun _ h => sub (List.mem_cons_of_mem _ h)
    have count (xs : Coefficients) (tail : List Coefficients) :
        prior + total (xs :: tail) = prior + xs.length + total tail := by
      simp [total, Nat.add_assoc]
    constructor
    · intro h
      obtain ⟨r, head, h⟩ := bind_ok h
      obtain ⟨tail, next, h⟩ := bind_ok h
      cases Except.ok.inj h
      obtain ⟨_, wire, cap, fits⟩ := (visit_iff w mem).mp (unwrap head)
      obtain ⟨rs, budget, moreFits⟩ := (ih rest cap tail).mp next
      rw [count]
      exact ⟨.cons wire rs, budget, List.forall_mem_cons.mpr ⟨fits, moreFits⟩⟩
    · rintro ⟨rs, budget, valid⟩
      cases rs with
      | @cons _ xs _ tail wire rs =>
        rw [count] at budget
        have le := Nat.le_add_right (prior + xs.length) (total tail)
        have cap : Budget limits (prior + xs.length) := ⟨le.trans budget.1, le.trans budget.2⟩
        obtain ⟨fits, moreFits⟩ := List.forall_mem_cons.mp valid
        have first := (visit_iff (mode := mode) (y := ⟨ix.field, xs⟩) w mem).mpr ⟨rfl, wire, cap, fits⟩
        have next := (ih (i := i + 1) rest cap tail).mpr ⟨rs, budget, moreFits⟩
        simp [readBlocks, first, next, Except.mapError, bind, Except.bind, pure, Except.pure]

include w in
public theorem whole_iff (out : Table) :
    read mode limits input = .ok out ↔
      out.field = ix.field ∧ Records limits.ipc input ix out.batches ∧
      Budget limits (total out.batches) ∧ ∀ xs ∈ out.batches, mode.Accepts ix.field xs := by
  have all := blocks (mode := mode) (i := 0) (prior := 0) w (fun _ h => h) (by simp [Budget]) out.batches
  rw [Nat.zero_add] at all
  rw [Decimal128.File.read, index_iff.mpr ⟨w⟩]
  change (readBlocks mode limits input ix 0 0 ix.blocks >>= fun bs => Except.ok (Table.mk ix.field bs)) =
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
    read mode limits input = .ok out ↔
      ∃ ix, Nonempty (IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
        Records limits.ipc input ix out.batches ∧ Budget limits (total out.batches) ∧
        ∀ xs ∈ out.batches, mode.Accepts ix.field xs := by
  constructor
  · intro h
    obtain ⟨ix, index, _⟩ := bind_ok h
    obtain ⟨w⟩ := index_iff.mp index
    exact ⟨ix, ⟨w⟩, (whole_iff w out).mp h⟩
  · rintro ⟨ix, ⟨w⟩, rest⟩
    exact (whole_iff w out).mpr rest

public theorem indexed_index {result : Option Result} (h : readAt mode limits input i = .ok result) :
    ∃ ix, Nonempty (IndexAt limits.ipc input ix) := by
  obtain ⟨ix, index, _⟩ := bind_ok h
  exact ⟨ix, index_iff.mp index⟩

private theorem batch_le {xs : Coefficients} {bs : List Coefficients} (h : xs ∈ bs) : xs.length ≤ total bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    change xs.length ≤ b.length + total bs
    rcases List.mem_cons.mp h with rfl | rest
    · omega
    · have := ih rest; omega

public theorem read_indexed {out : Table} (h : read mode limits input = .ok out) :
    readAt mode limits input i = .ok (out.batches[i]?.map (Result.mk out.field)) := by
  obtain ⟨ix, ⟨w⟩, eq, rs, budget, fits⟩ := (read_iff out).mp h
  unfold Records at rs
  have len := rs.length_eq
  by_cases hi : i < ix.blocks.length
  · have hj : i < out.batches.length := hi.trans_eq len
    have mem := List.getElem_mem hj
    have le := batch_le mem
    rw [List.getElem?_eq_getElem hj, Option.map_some]
    exact (indexed_iff w (List.getElem?_eq_getElem hi)).mpr
      ⟨eq, rs.get hi hj, ⟨le.trans budget.1, le.trans budget.2⟩, fits _ mem⟩
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i), Option.map_none]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.File
