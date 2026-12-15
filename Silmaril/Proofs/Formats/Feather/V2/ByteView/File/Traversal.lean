module

public import Silmaril.Formats.Feather.V2.ByteView.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.File.Index
import Silmaril.Proofs.Formats.Feather.V2.ByteView.File.Block

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.File

open Silmaril.Formats.Arrow (FileBlock Limits)
open Silmaril.Formats.Arrow.BinaryView
open Silmaril.Formats.Feather.V2.ByteView.File

variable {ipc : Limits} {limits : Column.Limits} {input : KBytes} {ix : Index} {i : Nat}
  {b : FileBlock} {rec : Record} {out : Observed}

private theorem index_ok (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix := by
  simp [index_eq w]

public theorem absent_iff (w : IndexAt ipc input ix) :
    readAt ipc limits input i = .ok none ↔ ix.blocks[i]? = none := by
  simp only [readAt, index_ok w, bind, Except.bind]
  cases ix.blocks[i]? with
  | none => simp [Option.mapM, pure, Except.pure]
  | some b =>
    cases h : readBlock ipc limits input ix.field b <;> simp [Option.mapM, h, Except.mapError]

public theorem indexed_iff (w : IndexAt ipc input ix) (pos : ix.blocks[i]? = some b)
    (fr : Framed ipc limits.dataBuffers input ix.field b) :
    readAt ipc limits input i = .ok (some rec) ↔ BlockAt ipc limits input ix.field b rec := by
  rw [← block_iff fr]
  cases h : readBlock ipc limits input ix.field b <;>
    simp [readAt, index_ok w, pos, Option.mapM, h, Except.mapError, bind, Except.bind]

public theorem indexed (w : IndexAt ipc input ix) (pos : ix.blocks[i]? = some b)
    (h : BlockAt ipc limits input ix.field b rec) : readAt ipc limits input i = .ok (some rec) :=
  (indexed_iff w pos ⟨h.1, h.2.elim fun frame _ => ⟨frame⟩⟩).mpr h

private theorem split_caps {x : Record} {xs : List Record} {r o : Nat} :
    (rows (x :: xs) ≤ r ∧ output (x :: xs) ≤ o) ↔
      (x.node.length ≤ r ∧ x.output ≤ o) ∧ (rows xs ≤ r - x.node.length ∧ output xs ≤ o - x.output) := by
  simp only [rows, output, List.map_cons, List.sum_cons]
  omega

private theorem blocks {r o : Nat} (hr : r ≤ limits.rows) (ho : o ≤ limits.outputBytes)
    (bs : List FileBlock) (xs : List Record) (frames : ∀ b ∈ bs, Framed ipc limits.dataBuffers input ix.field b) :
    readBlocks ipc limits input ix.field i r o bs = .ok xs ↔
      List.Forall₂ (BlockAt ipc limits input ix.field) bs xs ∧ rows xs ≤ r ∧ output xs ≤ o := by
  induction bs generalizing i xs r o with
  | nil => cases xs <;> simp [readBlocks, rows, output]
  | cons b more ih =>
    have tailFrames := fun b h => frames b (List.mem_cons_of_mem _ h)
    constructor
    · intro h
      cases first : readBlock ipc { limits with rows := r, outputBytes := o } input ix.field b with
      | error e => simp [readBlocks, first, Except.mapError, bind, Except.bind] at h
      | ok x =>
        have fr := frames b (by simp)
        have here := (block_iff (limits := { limits with rows := r, outputBytes := o }) fr).mp first
        obtain ⟨head, cap⟩ := (remaining_iff hr ho).mp here
        simp only [readBlocks, first, Except.mapError, bind, Except.bind] at h
        cases next : readBlocks ipc limits input ix.field (i + 1) (r - x.node.length) (o - x.output) more with
        | error e => simp [next] at h
        | ok tail =>
          rw [next] at h
          cases Except.ok.inj h
          obtain ⟨rest, total⟩ := (ih (by omega) (by omega) tail tailFrames).mp next
          exact ⟨.cons head rest, split_caps.mpr ⟨cap, total⟩⟩
    · rintro ⟨wire, total⟩
      cases wire with
      | @cons _ x _ tail head rest =>
        obtain ⟨cap, small⟩ := split_caps.mp total
        have first := block_eq ((remaining_iff hr ho).mpr ⟨head, cap⟩)
        have next := (ih (i := i + 1) (by omega) (by omega) tail tailFrames).mpr ⟨rest, small⟩
        simp [readBlocks, first, next, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem whole_iff (w : IndexAt ipc input ix)
    (frames : ∀ b ∈ ix.blocks, Framed ipc limits.dataBuffers input ix.field b) :
    read ipc limits input = .ok out ↔ Ordered ipc limits input ix out := by
  have all := blocks (i := 0) (limits := limits) (Nat.le_refl _) (Nat.le_refl _) ix.blocks out.batches frames
  rw [Ordered, ← all]
  cases out
  cases h : readBlocks ipc limits input ix.field 0 limits.rows limits.outputBytes ix.blocks <;>
    simp [Silmaril.Formats.Feather.V2.ByteView.File.read, index_ok w, h, bind, Except.bind, pure, Except.pure, eq_comm]

private theorem framed {xs : List Record}
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) ix.blocks xs) :
    ∀ b ∈ ix.blocks, Framed ipc limits.dataBuffers input ix.field b := by
  intro b hb
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
  have h := wire.get hn (hn.trans_eq wire.length_eq)
  exact ⟨h.1, h.2.elim fun frame _ => ⟨frame⟩⟩

public theorem whole (w : IndexAt ipc input ix) (h : Ordered ipc limits input ix out) :
    read ipc limits input = .ok out :=
  (whole_iff w (framed h.2.1)).mpr h

private theorem unique {bs : List FileBlock} {xs ys : List Record}
    (left : List.Forall₂ (BlockAt ipc limits input ix.field) bs xs)
    (right : List.Forall₂ (BlockAt ipc limits input ix.field) bs ys) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons head _ ih =>
    cases right with
    | cons other tail =>
      exact congrArg₂ List.cons (Except.ok.inj ((block_eq head).symm.trans (block_eq other))) (ih tail)

public theorem fits_iff (w : IndexAt ipc input ix) {xs : List Record}
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) ix.blocks xs) :
    (∃ result, read ipc limits input = .ok result) ↔ rows xs ≤ limits.rows ∧ output xs ≤ limits.outputBytes := by
  constructor
  · rintro ⟨result, eq⟩
    obtain ⟨_, other, bound⟩ := (whole_iff w (framed wire)).mp eq
    rwa [unique other wire] at bound
  · intro bound
    exact ⟨⟨ix.field, xs⟩, whole w ⟨rfl, wire, bound⟩⟩

public theorem read_indexed (w : IndexAt ipc input ix) (h : Ordered ipc limits input ix out) :
    readAt ipc limits input i = .ok out.batches[i]? := by
  have len := h.2.1.length_eq
  by_cases hi : i < ix.blocks.length
  · have hj := hi.trans_eq len
    rw [List.getElem?_eq_getElem hj]
    exact indexed w (List.getElem?_eq_getElem hi) (h.2.1.get hi hj)
  · rw [List.getElem?_eq_none (by omega : out.batches.length ≤ i)]
    exact (absent_iff w).mpr (List.getElem?_eq_none (by omega))

public theorem cuts (h : Ordered ipc limits input ix out) :
    out.batches.map Record.block = ix.blocks := by
  have exactBlocks {bs : List FileBlock} {rs : List Record}
      (hs : List.Forall₂ (BlockAt ipc limits input ix.field) bs rs) : rs.map Record.block = bs := by
    induction hs with
    | nil => rfl
    | cons head _ ih => simp [List.map_cons, (storage head).1, ih]
  exact exactBlocks h.2.1

private theorem stop {r o : Nat} (hr : r ≤ limits.rows) (ho : o ≤ limits.outputBytes)
    {front rest : List FileBlock} {xs : List Record} {err : Stream.BatchError}
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) front xs)
    (cap : rows xs ≤ r ∧ output xs ≤ o)
    (fail : readBlock ipc { limits with rows := r - rows xs, outputBytes := o - output xs }
      input ix.field b = .error err) :
    readBlocks ipc limits input ix.field i r o (front ++ b :: rest) = .error (.record (i + front.length) err) := by
  induction wire generalizing i r o with
  | nil =>
    simp only [rows, output, List.map_nil, List.sum_nil, Nat.sub_zero] at fail
    simp [readBlocks, fail, Except.mapError, bind, Except.bind]
  | @cons a x more tail head wire ih =>
    obtain ⟨here, small⟩ := split_caps.mp cap
    have first := block_eq ((remaining_iff hr ho).mpr ⟨head, here⟩)
    have next := ih (i := i + 1) (by omega) (by omega) small
      (by simpa [rows, output, Nat.sub_sub] using fail)
    simp [readBlocks, first, next, Except.mapError, bind, Except.bind]
    omega

public theorem record_error (w : IndexAt ipc input ix)
    {front rest : List FileBlock} {xs : List Record} {err : Stream.BatchError}
    (cut : ix.blocks = front ++ b :: rest)
    (wire : List.Forall₂ (BlockAt ipc limits input ix.field) front xs)
    (cap : rows xs ≤ limits.rows ∧ output xs ≤ limits.outputBytes)
    (fail : readBlock ipc { limits with rows := limits.rows - rows xs, outputBytes := limits.outputBytes - output xs }
      input ix.field b = .error err) :
    read ipc limits input = .error (.record front.length err) := by
  have stopped := stop (rest := rest) (i := 0) (Nat.le_refl _) (Nat.le_refl _) wire cap fail
  simp [Silmaril.Formats.Feather.V2.ByteView.File.read, index_ok w, cut, stopped, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.File
