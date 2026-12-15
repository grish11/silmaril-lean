module

public import Silmaril.Formats.Feather.V2.RunEndInt32.File.Defs
import Silmaril.Formats.Feather.V2.RunEndInt32.Thms
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File.Block

namespace Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.RunEndInt32 (Field Batch Layout FrameAt)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget)
open Silmaril.Formats.Feather.V2.RunEndInt32.File

variable {limits : Stream.Limits} {input : KBytes} {ix : Index} {i : Nat}

private theorem index_ok (w : IndexAt limits.ipc input ix) : readIndex limits.ipc input = .ok ix := by
  simp [index_eq w]

public theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index_ok w, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b =>
    cases h : readBlock limits ix.field input 0 0 b <;>
      simp [Option.mapM, h, Except.mapError]

public theorem indexed_iff {b : FileBlock} (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (batch : Batch) :
    readAt limits input i = .ok (some batch) ↔
      BlockAt limits.ipc ix.field input b batch ∧ Budget limits batch.decoded.rows.length batch.childCount := by
  have visited := block_iff (f := ix.field) (limits := limits) (p := 0) (c := 0) (b := b) (batch := batch) w.span.source
  simp only [Nat.zero_add] at visited
  rw [← visited]
  cases h : readBlock limits ix.field input 0 0 b <;>
    simp [readAt, index_ok w, pos, Option.mapM, h, Except.mapError, bind, Except.bind, eq_comm]

private theorem blocks {p c : Nat} (wf : input.wf = true) (start : Budget limits p c)
    (bs : List FileBlock) (out : List Batch) :
    readBlocks limits ix.field input i p c bs = .ok out ↔
      List.Forall₂ (BlockAt limits.ipc ix.field input) bs out ∧ Budget limits (p + parents out) (c + children out) := by
  induction bs generalizing i p c out with
  | nil => cases out <;> simp [readBlocks, parents, children, start]
  | cons b more ih =>
    constructor
    · intro h
      cases first : readBlock limits ix.field input p c b with
      | error e => simp [readBlocks, first, Except.mapError, bind, Except.bind] at h
      | ok x =>
        obtain ⟨wire, cap⟩ := (block_iff wf).mp first
        simp only [readBlocks, first, Except.mapError, bind, Except.bind] at h
        cases next : readBlocks limits ix.field input (i + 1) (p + x.decoded.rows.length) (c + x.childCount) more with
        | error e => simp [next] at h
        | ok tail =>
          rw [next] at h
          cases Except.ok.inj h
          obtain ⟨rest, total⟩ := (ih cap tail).mp next
          exact ⟨.cons wire rest, by simpa [parents, children, Nat.add_assoc] using total⟩
    · rintro ⟨wire, total⟩
      cases wire with
      | @cons _ x _ tail head rest =>
        have total' : Budget limits (p + x.decoded.rows.length + parents tail) (c + x.childCount + children tail) := by
          simpa [parents, children, Nat.add_assoc] using total
        have cap : Budget limits (p + x.decoded.rows.length) (c + x.childCount) :=
          ⟨(Nat.le_add_right ..).trans total'.1, (Nat.le_add_right ..).trans total'.2⟩
        have first := (block_iff (f := ix.field) wf).mpr ⟨head, cap⟩
        have next := (ih (i := i + 1) cap tail).mpr ⟨rest, total'⟩
        simp [readBlocks, first, next, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
      Budget limits (parents out.batches) (children out.batches) := by
  have all := blocks (ix := ix) (limits := limits) (i := 0) (p := 0) (c := 0) w.span.source
    (by simp [Budget]) ix.blocks out.batches
  simp only [Nat.zero_add] at all
  rw [← all]
  cases out
  cases h : readBlocks limits ix.field input 0 0 0 ix.blocks <;>
    simp [Silmaril.Formats.Feather.V2.RunEndInt32.File.read, index_ok w, h, bind, Except.bind, pure, Except.pure, eq_comm]

public theorem children_eq {ipc : Silmaril.Formats.Arrow.Limits} {f : Field}
    {bs : List FileBlock} {xs : List Batch} (w : List.Forall₂ (BlockAt ipc f input) bs xs) :
    children xs = 2 * runCount xs := by
  induction w with
  | nil => rfl
  | @cons _ x _ rest head _ ih =>
    change x.childCount + children rest = 2 * (x.decoded.runs.length + runCount rest)
    rw [cost head, ih, Nat.mul_add]

private theorem counts_le {x : Batch} {xs : List Batch} (mem : x ∈ xs) :
    x.decoded.rows.length ≤ parents xs ∧ x.childCount ≤ children xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    change x.decoded.rows.length ≤ y.decoded.rows.length + parents ys ∧ x.childCount ≤ y.childCount + children ys
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := ih rest
      omega

public theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? := by
  obtain ⟨_, rs, cap⟩ := (whole_iff w out).mp h
  have len := rs.length_eq
  by_cases hi : i < ix.blocks.length
  · have hj : i < out.batches.length := hi.trans_eq len
    have le := counts_le (List.getElem_mem hj)
    rw [List.getElem?_eq_getElem hj]
    exact (indexed_iff w (List.getElem?_eq_getElem hi) _).mpr
      ⟨rs.get hi hj, le.1.trans cap.1, le.2.trans cap.2⟩
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i)]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

/-- Propagate a block error after independently witnessing just the prefix. -/
private theorem after_prefix {f : Field} {p c : Nat} {front rest : List FileBlock}
    {xs : List Batch} {b : FileBlock} {err : Stream.BatchError}
    (wf : input.wf = true) (wire : List.Forall₂ (BlockAt limits.ipc f input) front xs)
    (cap : Budget limits (p + parents xs) (c + children xs))
    (fail : readBlock limits f input (p + parents xs) (c + children xs) b = .error err) :
    readBlocks limits f input i p c (front ++ b :: rest) = .error (.record (i + front.length) err) := by
  induction wire generalizing i p c with
  | nil =>
    simp only [parents, children, List.map_nil, List.sum_nil, Nat.add_zero] at fail
    simp [readBlocks, fail, Except.mapError, bind, Except.bind]
  | @cons a x more tail head wire ih =>
    have total : Budget limits (p + x.decoded.rows.length + parents tail) (c + x.childCount + children tail) := by
      simpa [parents, children, Nat.add_assoc] using cap
    have first := (block_iff (p := p) (c := c) wf).mpr
      ⟨head, (Nat.le_add_right ..).trans total.1, (Nat.le_add_right ..).trans total.2⟩
    have next := ih (i := i + 1) total (by simpa [parents, children, Nat.add_assoc] using fail)
    simp [readBlocks, first, next, Except.mapError, bind, Except.bind]
    omega

public theorem row_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Budget limits (parents xs) (children xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength) (short : limits.totalRows < parents xs + l.parent.length) :
    read limits input = .error (.record front.length .rowLimit) := by
  have fail := (block_eq (f := ix.field) (p := parents xs) (c := children xs) fr sz).trans
    (Silmaril.Formats.Feather.V2.RunEndInt32.row_limit fr ix.field _ _ short)
  have stop := after_prefix (i := 0) (p := 0) (c := 0) (rest := rest) (b := b) (err := .rowLimit)
    w.span.source wire (by simpa using cap) (by simpa using fail)
  simp [Silmaril.Formats.Feather.V2.RunEndInt32.File.read, index_ok w, cut, stop, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.RunEndInt32.File
