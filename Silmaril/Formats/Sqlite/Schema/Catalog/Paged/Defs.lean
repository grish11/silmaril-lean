module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Defs
public import Silmaril.Formats.Sqlite.File.PageRead.Defs
public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs

/-! Schema recognition relative to a fixed deterministic interpretation. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Silmaril.SQLite.Relational.Resolved (Language Schema)

variable {L : Language}

/-- Keep the catalog binding even when several stored declarations resolve alike. -/
abbrev Bound (L : Language) := Stored × Schema L

/-- Input is schema format and the whole ordered catalog (UTF-8 only).
Any dialect, expression language and resolution policy must be fixed in advance. -/
abbrev Resolver (L : Language) := Nat → Stored → Option (Schema L)

/-- An exact logical file witnesses every successful observation. The structural
tree contract checks the supplied header against the bytes on page 1. Only
the interpretation of the ordered catalog is defined by a function graph. -/
def RepresentsSchema (resolve? : Resolver L) (singlePage : Bool) (s : Bound L)
    (h : Integrity.Header) (r : PageRead) : Prop :=
  PageRead.HasCount r h.pageCount ∧
  ∃ file : Bytes, file.length = h.logicalLength ∧
    PageRead.Agrees h.pageSize r (PageRead.ByteSource.byte? file) ∧
    RepresentsAt singlePage s.1 file h ∧ resolve? h.schemaFormat s.1 = some s.2

/-- Reference adapter for a consistent exact-count source. Reads all logical
pages, even for the single-leaf restriction. Does not check global absence
outside the declared range. Callers must budget the materialized extent. -/
def readSchema? (resolve? : Resolver L) (singlePage : Bool)
    (h : Integrity.Header) (r : PageRead) : Option (Bound L) := do
  guard (h.geometryOk h.logicalLength ∧ h.logicalLength ≤ 1073741824)
  let chunks ← (List.range' 1 h.pageCount).mapM r
  guard (chunks.all fun bs => bs.length == h.pageSize)
  let rows ← readAt? singlePage (Bytes.ofList chunks.flatten) h
  let schema ← resolve? h.schemaFormat rows
  return (rows, schema)

/-- A concrete resolver for a singleton canonical STRICT inline declaration.
Fixed column hints are checked against the entire stored SQL. Reject a fragment
that would require an additional catalog row for a primary index. -/
def inline? (L : Language) (cols : InlinePrimary.Columns) : Resolver L := fun fmt rows => do
  let [row] ← rows.textRows? | none
  let e ← (InlinePrimary.elaborate fmt row cols).toOption
  let schema := e.fragment L
  guard (schema.entries = [⟨.table e.primary.tree, row.name, row.tableName⟩])
  return schema

end Silmaril.Formats.Sqlite.Schema.Catalog
