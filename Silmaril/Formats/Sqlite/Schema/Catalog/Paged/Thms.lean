module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Defs
public import Silmaril.Formats.Sqlite.Schema.Catalog.Thms
import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Paged.Read

/-! Recognition and transfer on the domain of consistent, exact-count page reads. -/

public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Silmaril.SQLite.Relational.Resolved (Language Schema)

variable {L : Language} {h : Integrity.Header} {r : PageRead}
variable {resolve? : Resolver L} {singlePage : Bool} {s : Bound L}

theorem RepresentsSchema.consistent (hs : RepresentsSchema resolve? singlePage s h r) :
    PageRead.Consistent h.pageSize r :=
  let ⟨_, _, agree, _⟩ := hs.2
  ⟨_, agree⟩

/-- The observation relation reduces to the structural bytes relation on any
exact file with these page reads. No identity of backend values is required. -/
theorem representsSchema_iff_file {file : Bytes} (hn : PageRead.HasCount r h.pageCount)
    (len : file.length = h.logicalLength)
    (agree : PageRead.Agrees h.pageSize r (PageRead.ByteSource.byte? file)) :
    RepresentsSchema resolve? singlePage s h r ↔
      RepresentsAt singlePage s.1 file h ∧ resolve? h.schemaFormat s.1 = some s.2 := by
  refine ⟨fun ⟨_, _, hl, ha, result⟩ => ?_, fun result => ⟨hn, file, len, agree, result⟩⟩
  exact (Proofs.Formats.Sqlite.Schema.Catalog.exact_unique hn hl len ha agree) ▸ result

theorem readSchema?_iff (resolve? : Resolver L) (singlePage : Bool) (s : Bound L)
    (hc : PageRead.Consistent h.pageSize r) (hn : PageRead.HasCount r h.pageCount) :
    readSchema? resolve? singlePage h r = some s ↔ RepresentsSchema resolve? singlePage s h r :=
  Proofs.Formats.Sqlite.Schema.Catalog.readSchema?_iff resolve? singlePage s hc hn

theorem schema_readable_iff (resolve? : Resolver L) (singlePage : Bool)
    (hc : PageRead.Consistent h.pageSize r) (hn : PageRead.HasCount r h.pageCount) :
    (readSchema? resolve? singlePage h r).isSome ↔
      ∃ s, RepresentsSchema resolve? singlePage s h r := by
  simp [Option.isSome_iff_exists, readSchema?_iff _ _ _ hc hn]

theorem RepresentsSchema.widen (hs : RepresentsSchema resolve? singlePage s h r) :
    RepresentsSchema resolve? false s h r := by
  obtain ⟨cnt, file, len, agree, stored, result⟩ := hs
  exact ⟨cnt, file, len, agree, stored.widen, result⟩

/-- Across both coverage choices the stored and resolved components agree. -/
theorem RepresentsSchema.unique {mode : Bool} {other : Bound L}
    (hs : RepresentsSchema resolve? singlePage s h r)
    (ho : RepresentsSchema resolve? mode other h r) : s = other :=
  Option.some.inj (((readSchema?_iff _ _ _ hs.consistent hs.1).mpr hs.widen).symm.trans
    ((readSchema?_iff _ _ _ ho.consistent ho.1).mpr ho.widen))

theorem RepresentsSchema.equiv {other : PageRead} (he : r.Equiv other) :
    RepresentsSchema resolve? singlePage s h r ↔ RepresentsSchema resolve? singlePage s h other :=
  iff_of_eq (he.transport (RepresentsSchema resolve? singlePage s h))

theorem readSchema?_equiv {other : PageRead} (he : r.Equiv other) :
    readSchema? resolve? singlePage h r = readSchema? resolve? singlePage h other :=
  he.transport (readSchema? resolve? singlePage h)

/-- For parsed images the domain assumptions follow from alignment of the two
supplied observations. Recognition itself checks the full Integrity header. -/
theorem readSchema?_image_iff {file : Bytes} {image : File.Image} (hp : File.parse? file = some image)
    (size : image.header.pageSize = h.pageSize) (count : image.pageCount = h.pageCount) :
    readSchema? resolve? singlePage h image.pageRead = some s ↔
      RepresentsSchema resolve? singlePage s h image.pageRead :=
  readSchema?_iff _ _ _ (size ▸ image.pageRead_consistent)
    (count ▸ File.Image.pageRead_hasCount_of_parse? hp)

/-- A parsed image without trailing pages may reuse the bytes reader directly. -/
theorem readSchema?_image_exact {file : Bytes} {image : File.Image} (hp : File.parse? file = some image)
    (size : image.header.pageSize = h.pageSize) (count : image.pageCount = h.pageCount)
    (extent : image.source.length = h.logicalLength) :
    readSchema? resolve? singlePage h image.pageRead = some s ↔
      readAt? singlePage image.source h = some s.1 ∧ resolve? h.schemaFormat s.1 = some s.2 := by
  have ha := File.image_agrees image image.header.pageSize
  rw [image.pages_self, size] at ha
  rw [readSchema?_image_iff hp size count, representsSchema_iff_file
    (count ▸ File.Image.pageRead_hasCount_of_parse? hp) extent ha, readAt?_iff]

theorem inline?_evidence {fmt : Nat} {cols : InlinePrimary.Columns} {rows : Stored}
    {schema : Schema L} (ok : inline? L cols fmt rows = some schema) :
    ∃ row, rows.textRows? = some [row] ∧ ∃ e : InlinePrimary.Elaboration fmt row cols,
      schema = e.fragment L ∧ schema.entries = [⟨.table e.primary.tree, row.name, row.tableName⟩] :=
  Proofs.Formats.Sqlite.Schema.Catalog.inline?_evidence ok

theorem inline?_complete {fmt : Nat} {cols : InlinePrimary.Columns} {rows : Stored}
    {row : Integrity.SchemaRow} (hr : rows.textRows? = some [row])
    (e : InlinePrimary.Elaboration fmt row cols)
    (he : (e.fragment L).entries = [⟨.table e.primary.tree, row.name, row.tableName⟩]) :
    inline? L cols fmt rows = some (e.fragment L) :=
  Proofs.Formats.Sqlite.Schema.Catalog.inline?_complete hr e he

theorem RepresentsSchema.inline_wf {cols : InlinePrimary.Columns}
    (hs : RepresentsSchema (inline? L cols) singlePage s h r) : s.2.WF := by
  obtain ⟨_, _, _, _, _, ok⟩ := hs
  obtain ⟨_, _, e, eq, _⟩ := inline?_evidence ok
  exact eq.symm ▸ e.fragmentWF L

end Silmaril.Formats.Sqlite.Schema.Catalog
