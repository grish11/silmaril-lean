module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Defs
import Silmaril.Formats.Sqlite.Schema.Catalog.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.Catalog

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.Catalog

variable {size : Nat} {r : PageRead}

/-- Concatenation preserves the position of every byte of every observed page. -/
private theorem collect (count start : Nat)
    (ok : ∀ j < count, ∃ bs, r (start + j) = some bs ∧ bs.length = size) :
    ∃ chunks, (List.range' start count).mapM r = some chunks ∧
      (chunks.all fun bs => bs.length == size) = true ∧
      chunks.flatten.length = count * size ∧
      ∀ j < count, ∀ bs, r (start + j) = some bs →
        ∀ i < size, chunks.flatten[j * size + i]? = bs[i]? := by
  induction count generalizing start with
  | zero => exact ⟨[], by simp⟩
  | succ count ih =>
    obtain ⟨b, hb, len⟩ := ok 0 (by omega)
    simp only [Nat.add_zero] at hb
    obtain ⟨tail, ht, hw, hl, atByte⟩ := ih (start + 1) fun j hj => by
      rw [show start + 1 + j = start + (j + 1) by omega]
      exact ok (j + 1) (by omega)
    refine ⟨b :: tail, by simp [List.range'_succ, hb, ht], by simp [len, hw],
      by simp [len, hl, Nat.succ_mul, Nat.add_comm], ?_⟩
    intro j hj bs read i hi
    cases j with
    | zero =>
      have eq : b = bs := Option.some.inj (hb.symm.trans read)
      simp [List.getElem?_append_left (show i < b.length by omega), ← eq]
    | succ j =>
      rw [List.flatten_cons, Nat.succ_mul, List.getElem?_append_right (by omega),
        show j * size + size + i - b.length = j * size + i by omega]
      apply atByte j (by omega) bs _ i hi
      rwa [show start + 1 + j = start + (j + 1) by omega]

private theorem byte_eq (file : Bytes) (i : Nat) :
    PageRead.ByteSource.byte? file i = file.toList[i]? :=
  PageRead.byteArray_byte_eq file.data i

private theorem snapshot {h : Integrity.Header}
    (hc : PageRead.Consistent h.pageSize r) (hn : PageRead.HasCount r h.pageCount) :
    ∃ chunks, (List.range' 1 h.pageCount).mapM r = some chunks ∧
      (chunks.all fun bs => bs.length == h.pageSize) = true ∧
      (Bytes.ofList chunks.flatten).length = h.logicalLength ∧
      PageRead.Agrees h.pageSize r (PageRead.ByteSource.byte? (Bytes.ofList chunks.flatten)) := by
  obtain ⟨chunks, read, widths, len, atByte⟩ := collect (r := r) (size := h.pageSize)
    h.pageCount 1 fun j hj => by
      obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp ((hn (1+j)).mpr (by omega))
      exact ⟨bs, hb, (hc.success hb).2.2⟩
  refine ⟨chunks, read, widths, by simpa [Integrity.Header.logicalLength] using len, ?_⟩
  intro n bs hp
  obtain ⟨lo, hi⟩ := (hn n).mp (by simp [hp])
  obtain ⟨sz, _, width⟩ := hc.success hp
  refine (PageRead.ofReader_eq_some_iff ..).mpr ⟨sz, lo, width, fun i hx => ?_⟩
  rw [byte_eq, Bytes.toList_ofList]
  exact atByte (n-1) (by omega) bs (by rwa [show 1 + (n-1) = n by omega]) i hx

theorem exact_unique {h : Integrity.Header} {a b : Bytes} (hn : PageRead.HasCount r h.pageCount)
    (ha : a.length = h.logicalLength) (hb : b.length = h.logicalLength)
    (ra : PageRead.Agrees h.pageSize r (PageRead.ByteSource.byte? a))
    (rb : PageRead.Agrees h.pageSize r (PageRead.ByteSource.byte? b)) : a = b := by
  apply Bytes.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < h.logicalLength
  · have bound : i / h.pageSize < h.pageCount :=
      Nat.div_lt_of_lt_mul (by simpa [Integrity.Header.logicalLength, Nat.mul_comm] using hi)
    obtain ⟨bs, read⟩ := Option.isSome_iff_exists.mp ((hn (i / h.pageSize + 1)).mpr ⟨Nat.succ_pos _, bound⟩)
    obtain ⟨pos, _, _, xa⟩ := (PageRead.ofReader_eq_some_iff ..).mp (ra _ _ read)
    obtain ⟨_, _, _, xb⟩ := (PageRead.ofReader_eq_some_iff ..).mp (rb _ _ read)
    have off := Nat.mod_lt i pos
    simpa [byte_eq, Nat.div_add_mod'] using (xa _ off).trans (xb _ off).symm
  · simp [Bytes.length_toList, ha, hb, hi]

variable {L : Silmaril.SQLite.Relational.Resolved.Language} {h : Integrity.Header}

theorem readSchema?_iff (resolve? : Resolver L) (singlePage : Bool) (s : Bound L)
    (hc : PageRead.Consistent h.pageSize r) (hn : PageRead.HasCount r h.pageCount) :
    readSchema? resolve? singlePage h r = some s ↔ RepresentsSchema resolve? singlePage s h r := by
  obtain ⟨chunks, read, widths, len, agrees⟩ := snapshot hc hn
  rcases s with ⟨rows, schema⟩
  simp [readSchema?, guard, pure, failure, read, Option.bind_eq_some_iff,
    Silmaril.Formats.Sqlite.Schema.Catalog.readAt?_iff, RepresentsSchema, hn]
  constructor
  · rintro ⟨_, _, stored, resolved⟩
    exact ⟨_, len, agrees, stored, resolved⟩
  · rintro ⟨file, extent, obs, stored, resolved⟩
    have eq := exact_unique hn extent len obs agrees
    obtain ⟨_, ht, _⟩ := stored.2.2.2
    have geom := (Integrity.Header.geometryOk_iff ..).mpr ht.scope.geometry
    rw [extent] at geom
    exact ⟨⟨geom, ht.scope.lockByte⟩, by simpa using widths, eq ▸ stored, resolved⟩

open Silmaril.Formats.Sqlite.Schema

theorem inline?_evidence {fmt : Nat} {cols : InlinePrimary.Columns} {rows : Stored}
    {s : Silmaril.SQLite.Relational.Resolved.Schema L} (ok : inline? L cols fmt rows = some s) :
    ∃ row, rows.textRows? = some [row] ∧ ∃ e : InlinePrimary.Elaboration fmt row cols,
      s = e.fragment L ∧ s.entries = [⟨.table e.primary.tree, row.name, row.tableName⟩] := by
  simp only [inline?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨rs, hr, ok⟩ := ok
  split at ok
  · simp [guard, Option.bind_eq_some_iff, pure, failure] at ok
    obtain ⟨e, _, entries, rfl⟩ := ok
    exact ⟨_, hr, e, rfl, entries⟩
  · contradiction

private theorem elaborate_selected {fmt : Nat} {row : Integrity.SchemaRow} {cols : InlinePrimary.Columns}
    (e : InlinePrimary.Elaboration fmt row cols) : InlinePrimary.elaborate fmt row cols = .ok e := by
  unfold InlinePrimary.elaborate
  rw [dite_eq_left e.modern, dite_eq_left ⟨e.owner, e.ordinary⟩, dite_eq_left ⟨e.plain, e.names⟩]
  split
  · rename_i p eq
    have : p = e.primary := List.cons.inj (eq.symm.trans e.sole) |>.1
    subst p
    rfl
  · rename_i eq
    simp [e.sole] at eq
  · have := e.sole
    grind

theorem inline?_complete {fmt : Nat} {cols : InlinePrimary.Columns} {rows : Stored}
    {row : Integrity.SchemaRow} (hr : rows.textRows? = some [row])
    (e : InlinePrimary.Elaboration fmt row cols)
    (he : (e.fragment L).entries = [⟨.table e.primary.tree, row.name, row.tableName⟩]) :
    inline? L cols fmt rows = some (e.fragment L) := by
  simp [inline?, hr, elaborate_selected e, Except.toOption, he, guard]

end Silmaril.Proofs.Formats.Sqlite.Schema.Catalog
