module

public import Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Defs
public import Silmaril.Formats.Sqlite.Record.Stream.Defs
import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Thms
import Silmaril.Formats.Sqlite.Record.Stream.Thms
import Silmaril.Formats.Sqlite.Sqlar.Native.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Sqlar.CheckedSource
open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Formats.Sqlite.Sqlar.CheckedSource
open Silmaril.Formats.Sqlite.BTree.Wire.Tree (Entry)
variable {α : Type} [PageRead.ByteSource α] [PageRead.Extent α]

private theorem exact_bytes (src : α) (bs : List UInt8) :
    PageRead.readExact? src 0 (PageRead.Extent.length src) = some bs ↔
    bs.length = PageRead.Extent.length src ∧
      ∀ i < bs.length, PageRead.ByteSource.byte? src i = bs[i]? := by
  rw [PageRead.readExact?_eq_some_iff]
  simp only [Nat.zero_add]
  grind

theorem rows_iff (src : α) (a : Trees) (rows : List Row) :
    rows? src a = some rows ↔ Represents src a rows := by
  simp only [rows?, Represents, Option.bind_eq_bind, Option.bind_eq_some_iff, exact_bytes,
    List.mapM_eq_some_iff_forall₂, guard]
  simp [pure, failure, and_assoc, BTree.Rooted.checkImage_iff]

theorem unique {src : α} {a b : Trees} {xs ys : List Row}
    (h : Represents src a xs) (k : Represents src b ys) : a = b ∧ xs = ys := by
  have left := (rows_iff ..).mpr h
  have right := (rows_iff ..).mpr k
  rcases a with ⟨s, t⟩
  rcases b with ⟨s', t'⟩
  obtain ⟨bs, len, bytes, image, schema, cat, _, hi, _, hr, hs, hc, _, ha, _⟩ := h
  obtain ⟨cs, len', bytes', image', schema', cat', _, hi', _, hr', hs', hc', _, hb, _⟩ := k
  have eq := ((exact_bytes src bs).mpr ⟨len, bytes⟩).symm.trans
    ((exact_bytes src cs).mpr ⟨len', bytes'⟩)
  cases Option.some.inj eq
  cases Option.some.inj (hi.symm.trans hi')
  have schemas : s = s' := (hr.image_unique hr').1
  subst s'
  cases Option.some.inj (hs.symm.trans hs')
  cases Option.some.inj (hc.symm.trans hc')
  have tables : t = t' := (ha.image_unique hb).1
  subst t'
  exact ⟨rfl, Option.some.inj (left.symm.trans right)⟩

private theorem table_payload {entries : List Entry} {slots : List (Int × List Value)}
    (h : BTree.Query.tableEntries? .utf8 entries = some slots) {s : Int × List Value}
    (mem : s ∈ slots) : ∃ id payload, Entry.tableRow id payload ∈ entries ∧
      BTree.Query.storageRow? .utf8 payload = some s.2 := by
  induction entries generalizing slots with
  | nil => simp [BTree.Query.tableEntries?] at h; subst slots; cases mem
  | cons e es ih =>
    cases e with
    | indexRecord _ => cases h
    | tableSeparator _ =>
      obtain ⟨id, payload, hm, hd⟩ := ih h mem
      exact ⟨id, payload, List.mem_cons_of_mem _ hm, hd⟩
    | tableRow id payload =>
      simp [BTree.Query.tableEntries?, Option.bind_eq_some_iff] at h
      obtain ⟨fields, hf, rest, hr, rfl⟩ := h
      rcases List.mem_cons.mp mem with rfl | ht
      · exact ⟨id, payload, by simp, hf⟩
      · obtain ⟨j, ps, hm, hd⟩ := ih hr ht
        exact ⟨j, ps, List.mem_cons_of_mem _ hm, hd⟩

theorem record_replay {src : α} {a : Trees} {rows : List Row} {r : Row}
    (h : Represents src a rows) (mem : r ∈ rows) :
    ∃ id payload record fields, Entry.tableRow id payload ∈ a.archive.entries ∧
      Record.parsePrefix? payload.length payload = some (record, []) ∧
      record.deparse = payload ∧ record.values? .utf8 = some fields ∧
      fields.toList = Native.columns r := by
  obtain ⟨_, _, _, _, _, _, slots, _, _, _, _, _, _, _, _, _, decoded, projected⟩ := h
  have slot : ∃ s ∈ slots, Native.row? s.2 = some r := by
    clear decoded
    induction projected with
    | nil => cases mem
    | cons head tail ih =>
      rcases List.mem_cons.mp mem with rfl | ht
      · exact ⟨_, by simp, head⟩
      · obtain ⟨s, hs, hr⟩ := ih ht
        exact ⟨s, List.mem_cons_of_mem _ hs, hr⟩
  obtain ⟨s, hs, hr⟩ := slot
  obtain ⟨id, payload, hm, hf⟩ := table_payload decoded hs
  simp only [BTree.Query.storageRow?, Record.decode?, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at hf
  obtain ⟨fields, ⟨record, hp, hv⟩, he⟩ := hf
  have replay : Record.parsePrefix? payload.length payload = some (record, []) := by
    simp [Record.parsePrefix?, hp]
  exact ⟨id, payload, record, fields, hm, replay,
    by simpa using (Record.parsePrefix?_iff.mp replay).2.2.2,
    hv, he.trans (Native.row_columns hr).symm⟩

end Silmaril.Proofs.Formats.Sqlite.Sqlar.CheckedSource
