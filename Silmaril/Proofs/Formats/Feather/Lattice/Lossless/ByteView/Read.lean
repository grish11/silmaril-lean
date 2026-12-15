module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Agreement
import Silmaril.Formats.Feather.V2.ByteView.File.Thms
import Silmaril.Formats.Feather.V2.ByteView.Thms
import Silmaril.Formats.Arrow.BinaryView.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView

open Silmaril.Formats.Arrow (FileBlock Limits)
open Silmaril.Formats.Arrow.BinaryView
open Silmaril.Formats.Feather.V2.ByteView
open Silmaril.Formats.Feather.Lattice.Lossless.ByteView

variable {ipc other : Limits} {limits more : Column.Limits} {input data : KBytes}
  {ix : File.Index} {a b : File.Observed}

public theorem native (h : Admitted ipc limits input a) :
    File.read ipc limits input = .ok a ∧ ∀ i, File.readAt ipc limits input i = .ok a.batches[i]? := by
  obtain ⟨_, ⟨w⟩, ordered⟩ := h
  exact ⟨File.whole w ordered, fun _ => File.read_indexed w ordered⟩

public theorem admitted_iff (w : File.IndexAt ipc input ix)
    (frames : ∀ block ∈ ix.blocks, File.Framed ipc limits.dataBuffers input ix.field block) :
    Admitted ipc limits input a ↔ File.read ipc limits input = .ok a :=
  ⟨fun h => (native h).1, fun r => ⟨ix, ⟨w⟩, (File.whole_iff w frames).mp r⟩⟩

public theorem physical (w : File.IndexAt ipc input ix) (h : Admitted ipc limits input a) :
    a.field = ix.field ∧ a.batches.map File.Record.block = ix.blocks ∧
      List.Forall₂ (File.BlockAt ipc limits input a.field) ix.blocks a.batches := by
  obtain ⟨j, ⟨idx⟩, ordered⟩ := h
  have same : ix = j := by
    have e := (File.index_eq w).symm.trans (File.index_eq idx)
    simpa using e
  subst j
  exact ⟨ordered.1, File.cuts ordered, ordered.1.symm ▸ ordered.2.1⟩

private theorem octets {buffers : Column.Buffers} {max : Nat} {ids : List Nat} {xs : List (Option KBytes)}
    (slots : Column.SlotsWire buffers max ids xs) :
    visible .binary (logical .binary xs) = Column.valueByteCount xs := by
  induction xs generalizing ids with
  | nil => rfl
  | cons x xs ih =>
    cases ids with
    | nil => cases slots
    | cons i is =>
      have head : ((x.map KBytes.toList).map List.length).getD 0 = (x.map KBytes.len).getD 0 := by
        cases x with
        | none => rfl
        | some v =>
          have wf := (readBinary_extent ((readBinary_iff ..).mpr slots.1.2)).1
          exact KBytes.length_toList v wf
      exact congrArg₂ (· + ·) head (ih slots.2)

private theorem cost {node : Silmaril.Formats.Arrow.FieldNode} {nullable : Bool} {buffers : Column.Buffers}
    {k : Schema.Kind} {values : Schema.Values k} (slots : ValuesAt limits node nullable buffers k values) :
    visible k (logical k values) = File.bytes k values := by
  cases k
  · exact octets slots.2.1
  · rfl

public theorem record {f : Schema.Field} {block : FileBlock} {rec : File.Record}
    (wire : File.BlockAt ipc limits input f block rec) :
    rec.field = f ∧ HEq (piece f.kind rec) (logical rec.field.kind rec.values) ∧
      (piece f.kind rec).length = rec.node.length ∧ visible f.kind (piece f.kind rec) = rec.output := by
  obtain ⟨_, field, count, _⟩ := File.storage wire
  have len (k : Schema.Kind) (values : Schema.Values k) :
      (logical k values).length = (File.counts k values).1 := by
    cases k
    · exact List.length_map ..
    · rfl
  have bound : visible rec.field.kind (logical rec.field.kind rec.values) = rec.output := by
    obtain ⟨_, w, values, slots, rfl⟩ := wire
    exact cost slots
  subst f
  simp only [piece, ↓reduceDIte, len, count]
  exact ⟨True.intro, HEq.rfl, True.intro, bound⟩

private theorem totals {bs : List FileBlock} {rs : List File.Record} {f : Schema.Field}
    (wire : List.Forall₂ (File.BlockAt ipc limits input f) bs rs) :
    (rs.flatMap (piece f.kind)).length = File.rows rs ∧
      visible f.kind (rs.flatMap (piece f.kind)) = File.output rs := by
  induction wire with
  | nil => exact ⟨rfl, rfl⟩
  | cons head _ ih =>
    have info := (record head).2.2
    simp only [List.flatMap_cons, List.length_append, visible, List.map_append, List.sum_append]
    exact ⟨congrArg₂ Nat.add info.1 ih.1, congrArg₂ Nat.add info.2 ih.2⟩

public theorem charges (h : Admitted ipc limits input a) :
    (observe a).rowCount = File.rows a.batches ∧ visible a.field.kind (flat a) = File.output a.batches := by
  obtain ⟨_, _, field, blocks, _⟩ := h
  rw [height, flat, field]
  exact totals blocks

public theorem common_iff (left : Admitted ipc limits input a) (right : Admitted other more data b) :
    (File.read ipc limits input).map observe = (File.read other more data).map observe ↔
      a.field = b.field ∧ File.rows a.batches = File.rows b.batches ∧ HEq (flat a) (flat b) := by
  rw [(native left).1, (native right).1, ← (charges left).1, ← (charges right).1, height, height]
  simpa [Except.map] using same_iff a b

public theorem visible_eq (left : Admitted ipc limits input a) (right : Admitted other more data b)
    (eq : observe a = observe b) :
    File.rows a.batches = File.rows b.batches ∧ File.output a.batches = File.output b.batches := by
  have same {k l : Schema.Kind} (xs : List (Option (Value k))) (ys : List (Option (Value l)))
      (kinds : k = l) (slots : HEq xs ys) : visible k xs = visible l ys := by
    subst l
    rw [eq_of_heq slots]
  obtain ⟨field, _, vals⟩ := (same_iff a b).mp eq
  rw [← (charges left).1, ← (charges right).1, ← (charges left).2, ← (charges right).2, eq]
  exact ⟨rfl, same _ _ (congrArg Schema.Field.kind field) vals⟩

public theorem bounds (h : Admitted ipc limits input a) :
    (observe a).rowCount ≤ limits.rows ∧ visible a.field.kind (flat a) ≤ limits.outputBytes := by
  rw [(charges h).1, (charges h).2]
  obtain ⟨_, _, _, _, bound⟩ := h
  exact bound

private theorem resize_ordered {n m : Nat} (hr : n ≤ limits.rows) (ho : m ≤ limits.outputBytes) :
    File.Ordered ipc { limits with rows := n, outputBytes := m } input ix a ↔
      File.Ordered ipc limits input ix a ∧ File.rows a.batches ≤ n ∧ File.output a.batches ≤ m := by
  have resize {bs : List FileBlock} {rs : List File.Record} (r : File.rows rs ≤ n) (o : File.output rs ≤ m) :
      List.Forall₂ (File.BlockAt ipc { limits with rows := n, outputBytes := m } input ix.field) bs rs ↔
        List.Forall₂ (File.BlockAt ipc limits input ix.field) bs rs := by
    induction rs generalizing bs with
    | nil => simp
    | cons x xs ih =>
      change x.node.length + File.rows xs ≤ n at r
      change x.output + File.output xs ≤ m at o
      cases bs with
      | nil => simp
      | cons b bs =>
        rw [List.forall₂_cons, List.forall₂_cons, File.remaining_iff hr ho, ih (by omega) (by omega)]
        have : x.node.length ≤ n ∧ x.output ≤ m := by omega
        tauto
  constructor
  · rintro ⟨eq, wire, r, o⟩
    exact ⟨⟨eq, (resize r o).mp wire, r.trans hr, o.trans ho⟩, r, o⟩
  · rintro ⟨⟨eq, wire, _⟩, r, o⟩
    exact ⟨eq, (resize r o).mpr wire, r, o⟩

public theorem tighten_iff (h : Admitted ipc limits input a) {n m : Nat}
    (hr : n ≤ limits.rows) (ho : m ≤ limits.outputBytes) :
    Admitted ipc { limits with rows := n, outputBytes := m } input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ visible a.field.kind (flat a) ≤ m := by
  rw [(charges h).1, (charges h).2]
  constructor
  · rintro ⟨ix, idx, tight⟩
    obtain ⟨full, cap⟩ := (resize_ordered hr ho).mp tight
    have accepted := (native (show Admitted ipc limits input b from ⟨ix, idx, full⟩)).1
    have eq := Except.ok.inj (accepted.symm.trans (native h).1)
    exact ⟨eq, eq ▸ cap⟩
  · rintro ⟨rfl, cap⟩
    obtain ⟨ix, idx, full⟩ := h
    exact ⟨ix, idx, (resize_ordered hr ho).mpr ⟨full, cap⟩⟩

public theorem buffer_bound (w : File.IndexAt ipc input ix) (h : Admitted ipc limits input a)
    {block : FileBlock} (mem : block ∈ ix.blocks)
    (fr : File.Frame ipc limits.dataBuffers input ix.field block) :
    fr.frame.buffers.byteCount ≤ limits.bufferBytes := by
  obtain ⟨field, _, wire⟩ := physical w h
  rw [field] at wire
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, other, values, slots, _⟩ := wire.get hn (hn.trans_eq wire.length_eq)
  have eq := Except.ok.inj ((bind_eq (limits := limits) (f := ix.field) fr).symm.trans
    (bind_eq (limits := limits) (f := ix.field) other))
  rw [eq]
  have bound (k : Schema.Kind) (vs : Schema.Values k)
      (ok : ValuesAt limits other.frame.metadata.node ix.field.nullable other.frame.buffers k vs) :
      other.frame.buffers.byteCount ≤ limits.bufferBytes := by
    cases k
    · exact ok.1.2.2.1
    · obtain ⟨_, bytes, _⟩ := ok
      exact bytes.1.2.2.1
  exact bound _ values slots

public theorem tighten_agree (left : Admitted ipc limits input a) (right : Admitted ipc limits data b)
    (eq : observe a = observe b) {n m : Nat} (hr : n ≤ limits.rows) (ho : m ≤ limits.outputBytes) :
    Admitted ipc { limits with rows := n, outputBytes := m } input a ↔
      Admitted ipc { limits with rows := n, outputBytes := m } data b := by
  obtain ⟨_, bytes⟩ := visible_eq left right eq
  rw [tighten_iff left hr ho, tighten_iff right hr ho, (charges left).2, (charges right).2, bytes, eq]
  simp

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView
