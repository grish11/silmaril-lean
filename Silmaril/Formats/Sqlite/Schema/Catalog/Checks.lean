module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.Catalog.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.Catalog.Thms

/-! Expected values from stock SQLite in rowid order. These are evaluated regressions. -/
namespace Silmaril.Formats.Sqlite.Schema.Catalog

private def mixed : Bytes := ⟨include_bytes "data/mixed.db"⟩
private def interior : Bytes := ⟨include_bytes "data/interior.db"⟩
private def freeblock : Bytes := ⟨include_bytes "../../Integrity/Interior/data/schema-interior.db"⟩

private def entry (id : Int64) (kind name owner : String) (root : Int64) (sql : Value) :
    Int64 × List Value :=
  (id, [.text kind, .text name, .text owner, .integer root, sql])

private def expected : Stored := [
  entry 1 "table" "t" "t" 2 (.text "CREATE TABLE t(a TEXT UNIQUE, b INTEGER PRIMARY KEY) STRICT"),
  entry 2 "index" "sqlite_autoindex_t_1" "t" 3 .null,
  entry 3 "index" "e" "t" 4 (.text "CREATE INDEX e ON t(lower(a) COLLATE NOCASE DESC) WHERE b>0"),
  entry 4 "table" "w" "w" 5 (.text "CREATE TABLE w(k INT PRIMARY KEY) STRICT, WITHOUT ROWID"),
  entry 5 "view" "v" "v" 0 (.text "CREATE VIEW v AS SELECT a FROM t"),
  entry 6 "trigger" "tr" "t" 0 (.text "CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT new.a,new.b; END")]

#guard read? true mixed == some expected
#guard read? false mixed == some expected
#guard expected.textRows?.isNone

private def extra : Stored := [
  entry 7 "view" "v0" "v0" 0 (.text "CREATE VIEW v0 AS SELECT a, b FROM t"),
  entry 8 "view" "v1" "v1" 0 (.text "CREATE VIEW v1 AS SELECT a, b FROM t")]

#guard (read? true interior).isNone
#guard read? false interior == some (expected ++ extra)
#guard extra.textRows?.map (List.map Integrity.SchemaRow.name) == some ["v0", "v1"]

#guard (read? false freeblock).isNone
#guard (read? false (Bytes.ofList (mixed.toList.take 512))).isNone
#guard !fieldsOK 4 (entry 1 "table" "x" "x" 5 .null).2
#guard fieldsOK 1 [.text "unknown", .text "x", .text "x", .null, .text ""]
-- Without the decoded check, filterMap in Cell.record could yield a plausible five-field row.
#guard (row? 2 ⟨0, 0, 0, some 1, none :: (entry 1 "table" "x" "x" 2 (.text "")).2.map some⟩).isNone

end Silmaril.Formats.Sqlite.Schema.Catalog
