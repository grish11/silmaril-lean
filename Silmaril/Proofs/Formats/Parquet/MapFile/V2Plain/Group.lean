module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
import Silmaril.Formats.Parquet.MapPage.V2Plain.Thms
import Silmaril.Formats.Parquet.Footer.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain

open Silmaril.Formats Parquet MapFile.V2Plain
open MapPage.V2Plain (Pages Chunk Side keys values)

variable {l : Limits} {r : Root} {g : Footer.RowGroup} {b : Binding} {rs : List Row}

public theorem span {start : Nat} {path : List String} {c : Footer.ColumnChunk} {s : Footer.Span}
    (h : Column start path c s) : Page.columnSpan start c.metadata = some s := by
  obtain ⟨_, _, _, _, dict, _⟩ := h.profile
  simpa [Page.columnSpan, dict] using Footer.checkDataSpan_some_iff.mpr h.interval

private theorem width (project : Entry → Option Int32) (row : Row) :
    (ListPage.rowEvents (row.map (List.map project))).length = max 1 (row.getD []).length := by
  cases row with
  | none => rfl
  | some xs => cases xs <;> simp [ListPage.rowEvents]

public theorem projection (project : Entry → Option Int32) (rs : List Row) :
    ((rs.map (fun row => row.map (List.map project))).flatMap ListPage.rowEvents).length =
      leafSlots rs := by
  induction rs with
  | nil => rfl
  | cons row rest ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, width, ih,
      leafSlots, List.sum_cons]

public theorem reconciled {o : Origin l r} {ks vs : Pages} (h : Paired o g b ks vs rs) :
    (leafSlots rs : Int) = b.key.metadata.numValues ∧ (leafSlots rs : Int) = b.value.metadata.numValues := by
  rw [← h.keyCount, ← h.valueCount, (MapPage.V2Plain.chunk h.key).2.1, (MapPage.V2Plain.chunk h.value).2.1,
    h.keys, h.values]
  unfold keys values
  rw [projection, projection]
  exact ⟨rfl, rfl⟩

public theorem group_read (o : Origin l r) (w : o.Group g rs) :
    readGroup l.file o.bytes o.footer.start g = .ok rs ∧
      rs.length = g.numRows.toNat ∧ 2 * leafSlots rs = slotCount g := by
  obtain ⟨b, ks, vs, h⟩ := w
  have pair := (MapPage.V2Plain.pair_iff h.key h.value).mpr ⟨h.keys, h.values⟩
  obtain ⟨k, v⟩ := reconciled h
  have rows := h.rows
  refine ⟨?_, by omega, by simp [slotCount, h.binding.columns, ← k, ← v]; omega⟩
  simp [readGroup, h.binding.columns, h.binding.key.profile, h.binding.value.profile,
    span h.binding.key, span h.binding.value, pair, rows, ← k, ← v,
    Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem pair_error (o : Origin l r) (h : Local o.names o.footer.start g b)
    {cause : MapPage.V2Plain.Error}
    (bad : MapPage.V2Plain.readPair o.bytes (leaf l.file b.keys) (leaf l.file b.values) = .error cause) :
    readGroup l.file o.bytes o.footer.start g = .error (.pair cause) := by
  simp [readGroup, h.columns, h.key.profile, h.value.profile, span h.key, span h.value, bad,
    Except.mapError, bind, Except.bind]

variable {side : Side} {src : Bytes} {x : MapPage.V2Plain.Leaf} {start pos n : Nat}

private theorem propagate (inside : x.span.stop ≤ src.length) (prefix_ : Before side src x start pos n)
    (fuel : Nat) {cause : MapPage.V2Plain.Error} (err : MapPage.V2Plain.pages side src x pos fuel = .error cause) :
    MapPage.V2Plain.pages side src x start (n + fuel) = .error cause := by
  induction prefix_ with
  | nil => simpa using err
  | cons here _ ih =>
    obtain ⟨read, lt, bound, _⟩ := MapPage.V2Plain.frame inside here
    rw [Nat.succ_add, MapPage.V2Plain.pages]
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le lt bound), read, ih err, Except.mapError, bind, Except.bind]

public theorem chunk_error (positive : x.span.start < x.span.stop) (inside : x.span.stop ≤ src.length)
    (before : Before side src x x.span.start pos n) (room : n < x.framing.maxPages) (atPage : pos < x.span.stop)
    {cause : ListPage.V2Plain.Failure} (bad : MapPage.V2Plain.readPage side src x pos = .error cause) :
    MapPage.V2Plain.readChunk side src x = .error (.page side pos cause) := by
  let fuel := x.framing.maxPages - n - 1
  have step : MapPage.V2Plain.pages side src x pos (fuel + 1) = .error (.page side pos cause) := by
    simp [MapPage.V2Plain.pages, Nat.ne_of_lt atPage, bad, Except.mapError, bind, Except.bind]
  have result := propagate inside before _ step
  rw [show n + (fuel + 1) = x.framing.maxPages by omega] at result
  simp [MapPage.V2Plain.readChunk, positive, inside, result]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain
