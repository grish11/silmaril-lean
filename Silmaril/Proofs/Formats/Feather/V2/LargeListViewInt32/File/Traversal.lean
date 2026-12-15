module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.File.Defs
import Silmaril.Formats.Feather.V2.LargeListViewInt32.Thms
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File.Index
import Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File.Block

namespace Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.LargeListViewInt32 (Field Batch ViewsAt)
open Silmaril.Formats.Feather.V2.ListViewInt32 (Layout FrameAt View visible materialized)
open Silmaril.Formats.Feather.V2.ListInt32.File (Budget)
open Silmaril.Formats.Feather.V2.LargeListViewInt32.File

variable {limits : Stream.Limits} {input : KBytes} {ix : Index} {i available : Nat}

private theorem index_ok (w : IndexAt limits.ipc input ix) : readIndex limits.ipc input = .ok ix := by
  simp [index_eq w]

public theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits available input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index_ok w, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b =>
    cases h : readBlock limits available ix.field input 0 0 b <;>
      simp [Option.mapM, h, Except.mapError]

public theorem indexed_iff {b : FileBlock} (w : IndexAt limits.ipc input ix)
    (pos : ix.blocks[i]? = some b) (batch : Batch) :
    readAt limits available input i = .ok (some batch) ↔
      BlockAt limits.ipc ix.field input b batch ∧
        Within limits available batch.decoded.rows.length batch.childCount (visible batch.decoded.views) := by
  have visited := block_iff (f := ix.field) (limits := limits) (available := available)
    (p := 0) (c := 0) (b := b) (batch := batch) w.span.source
  simp only [Nat.zero_add] at visited
  rw [← visited]
  cases h : readBlock limits available ix.field input 0 0 b <;>
    simp [readAt, index_ok w, pos, Option.mapM, h, Except.mapError, bind, Except.bind, eq_comm]

/-- The first record fits and subtraction leaves enough for every later
record exactly when the three independent totals fit. -/
private theorem split_cap {p c : Nat} {x : Batch} {xs : List Batch} :
    Within limits available (p + parents (x :: xs)) (c + children (x :: xs)) (copies (x :: xs)) ↔
      Within limits available (p + x.decoded.rows.length) (c + x.childCount) (visible x.decoded.views) ∧
      Within limits (available - visible x.decoded.views)
        (p + x.decoded.rows.length + parents xs) (c + x.childCount + children xs) (copies xs) := by
  simp only [Within, Budget, parents, children, copies, List.map_cons, List.sum_cons]
  omega

private theorem blocks {p c : Nat} (wf : input.wf = true) (start : Budget limits p c)
    (bs : List FileBlock) (out : List Batch) :
    readBlocks limits ix.field input available i p c bs = .ok out ↔
      List.Forall₂ (BlockAt limits.ipc ix.field input) bs out ∧
        Within limits available (p + parents out) (c + children out) (copies out) := by
  induction bs generalizing i p c available out with
  | nil => cases out <;> simp [readBlocks, parents, children, copies, Within, start]
  | cons b more ih =>
    constructor
    · intro h
      cases first : readBlock limits available ix.field input p c b with
      | error e => simp [readBlocks, first, Except.mapError, bind, Except.bind] at h
      | ok x =>
        obtain ⟨wire, cap⟩ := (block_iff wf).mp first
        simp only [readBlocks, first, Except.mapError, bind, Except.bind] at h
        cases next : readBlocks limits ix.field input (available - visible x.decoded.views) (i + 1)
            (p + x.decoded.rows.length) (c + x.childCount) more with
        | error e => simp [next] at h
        | ok tail =>
          rw [next] at h
          cases Except.ok.inj h
          obtain ⟨rest, total⟩ := (ih cap.1 tail).mp next
          exact ⟨.cons wire rest, split_cap.mpr ⟨cap, total⟩⟩
    · rintro ⟨wire, total⟩
      cases wire with
      | @cons _ x _ tail head rest =>
        obtain ⟨cap, remaining⟩ := split_cap.mp total
        have first := (block_iff wf).mpr ⟨head, cap⟩
        have next := (ih (i := i + 1) cap.1 tail).mpr ⟨rest, remaining⟩
        simp [readBlocks, first, next, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem whole_iff (w : IndexAt limits.ipc input ix) (out : Observed) :
    read limits available input = .ok out ↔ out.field = ix.field ∧
      List.Forall₂ (BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
      Within limits available (parents out.batches) (children out.batches) (copies out.batches) := by
  have all := blocks (ix := ix) (limits := limits) (available := available) (i := 0) (p := 0) (c := 0) w.span.source
    (by simp [Budget]) ix.blocks out.batches
  simp only [Nat.zero_add] at all
  rw [← all]
  cases out
  cases h : readBlocks limits ix.field input available 0 0 0 ix.blocks <;>
    simp [Silmaril.Formats.Feather.V2.LargeListViewInt32.File.read, index_ok w, h, bind, Except.bind, pure, Except.pure, eq_comm]

public theorem totals {ipc : Silmaril.Formats.Arrow.Limits} {f : Field}
    {bs : List FileBlock} {xs : List Batch} (w : List.Forall₂ (BlockAt ipc f input) bs xs) :
    children xs = (xs.map fun x => x.decoded.children.length).sum ∧
      copies xs = (xs.map fun x => materialized x.decoded.rows).sum := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | @cons _ x _ rest head _ ih =>
    exact ⟨congrArg₂ Nat.add (cost head).1 ih.1, congrArg₂ Nat.add (cost head).2 ih.2⟩

private theorem counts_le {x : Batch} {xs : List Batch} (mem : x ∈ xs) :
    x.decoded.rows.length ≤ parents xs ∧ x.childCount ≤ children xs ∧ visible x.decoded.views ≤ copies xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    change x.decoded.rows.length ≤ y.decoded.rows.length + parents ys ∧
      x.childCount ≤ y.childCount + children ys ∧ visible x.decoded.views ≤ visible y.decoded.views + copies ys
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := ih rest
      omega

public theorem read_indexed (w : IndexAt limits.ipc input ix) {out : Observed}
    (h : read limits available input = .ok out) :
    readAt limits available input i = .ok out.batches[i]? := by
  obtain ⟨_, rs, cap⟩ := (whole_iff w out).mp h
  have len := rs.length_eq
  by_cases hi : i < ix.blocks.length
  · have hj : i < out.batches.length := hi.trans_eq len
    have le := counts_le (List.getElem_mem hj)
    rw [List.getElem?_eq_getElem hj]
    exact (indexed_iff w (List.getElem?_eq_getElem hi) _).mpr
      ⟨rs.get hi hj, ⟨le.1.trans cap.1.1, le.2.1.trans cap.1.2⟩, le.2.2.trans cap.2⟩
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i)]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

/-- Advance through a witnessed prefix. No payload in the suffix is visited. -/
private theorem after_prefix {f : Field} {p c : Nat} {front rest : List FileBlock}
    {xs : List Batch} {b : FileBlock} {err : Stream.BatchError}
    (wf : input.wf = true) (wire : List.Forall₂ (BlockAt limits.ipc f input) front xs)
    (cap : Within limits available (p + parents xs) (c + children xs) (copies xs))
    (fail : readBlock limits (available - copies xs) f input (p + parents xs) (c + children xs) b = .error err) :
    readBlocks limits f input available i p c (front ++ b :: rest) = .error (.record (i + front.length) err) := by
  induction wire generalizing i p c available with
  | nil =>
    simp only [parents, children, copies, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero] at fail
    simp [readBlocks, fail, Except.mapError, bind, Except.bind]
  | @cons a x more tail head wire ih =>
    obtain ⟨here, remaining⟩ := split_cap.mp cap
    have first := (block_iff wf).mpr ⟨head, here⟩
    have next := ih (i := i + 1) remaining
      (by simpa [parents, children, copies, Nat.add_assoc, Nat.sub_sub] using fail)
    simp [readBlocks, first, next, Except.mapError, bind, Except.bind]
    omega

private theorem stop (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock} {err : Stream.BatchError}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Within limits available (parents xs) (children xs) (copies xs))
    (fail : readBlock limits (available - copies xs) ix.field input (parents xs) (children xs) b = .error err) :
    read limits available input = .error (.record front.length err) := by
  have errAt := after_prefix (i := 0) (p := 0) (c := 0) (rest := rest) (b := b) (err := err)
    (available := available) w.span.source wire (by simpa using cap) (by simpa using fail)
  simp [Silmaril.Formats.Feather.V2.LargeListViewInt32.File.read, index_ok w, cut, errAt, bind, Except.bind]

public theorem count_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Within limits available (parents xs) (children xs) (copies xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength)
    (short : ¬ Budget limits (parents xs + l.parent.length) (children xs + l.child.length)) :
    read limits available input =
      .error (.record front.length (if limits.totalRows < parents xs + l.parent.length then .rowLimit else .childLimit)) :=
  stop w cut wire cap (count_error fr sz short)

public theorem visible_limit (w : IndexAt limits.ipc input ix)
    {front rest : List FileBlock} {xs : List Batch} {b : FileBlock}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt limits.ipc ix.field input) front xs)
    (cap : Within limits available (parents xs) (children xs) (copies xs))
    {size : Nat} {l : Layout} (fr : FrameAt limits input b.offset size b.bodyLength l)
    (sz : 8 + size = b.metadataLength)
    (counts : Budget limits (parents xs + l.parent.length) (children xs + l.child.length))
    {vs : List View} (ranges : ViewsAt l (input.slice (b.offset + b.metadataLength) b.bodyLength) vs)
    (short : available < copies xs + visible vs) :
    read limits available input = .error (.record front.length .childLimit) := by
  apply stop w cut wire cap
  rw [block_eq fr sz]
  rw [← sz, ← Nat.add_assoc] at ranges
  have prior := cap.2
  exact Silmaril.Formats.Feather.V2.LargeListViewInt32.visible_limit fr ranges _ _ _ _ counts.1 counts.2 (by omega)

end Silmaril.Proofs.Formats.Feather.V2.LargeListViewInt32.File
