module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Thms

namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Silmaril.SQLite.Relational.Resolved (Language)

private def file : Bytes := ⟨include_bytes "data/clustered.db"⟩
private def lang : Language := ⟨fun _ => Empty, Empty.elim, Empty, Empty.elim, fun _ => Empty⟩
private def cols : InlinePrimary.Columns := [⟨"k", .strict .int, none, false⟩]

private def stored (suffix : String) : Stored :=
  [(1, [.text "table", .text "t", .text "t", .integer 2,
    .text ("CREATE TABLE \"t\"(\"k\" INT PRIMARY KEY DESC) STRICT" ++ suffix)])]

private def check (mode : Bool) : Bool := Id.run do
  let some image := File.parse? file | return false
  let some h := Integrity.decodeHeader? file | return false
  let run := readSchema? (inline? lang cols) mode
  let some (rows, schema) := run h image.pageRead | return false
  let [(table, _)] := schema.relations.tables | return false
  let .withoutRowid key := table.layout | return false
  return rows == stored ", WITHOUT ROWID" &&
    key.first.value.val == 0 && key.first.direction == .desc &&
    schema.entries == [⟨.table .index, "t", "t"⟩] &&
    (run { h with freelistCount := 1 } image.pageRead).isNone &&
    (run h (fun n => if n = 2 then none else image.pageRead n)).isNone &&
    (run h (fun n => if n = 2 then some [] else image.pageRead n)).isNone

#guard check true
#guard check false
#guard (inline? lang [⟨"k", .strict .integer, none, false⟩] 4
  [(9, [.text "table", .text "t", .text "t", .integer 2,
    .text "CREATE TABLE \"t\"(\"k\" INTEGER PRIMARY KEY) STRICT"])]).any fun schema =>
      schema.entries == [⟨.table .table, "t", "t"⟩]
-- The rowid layout needs a separate primary index. An isolated table row is insufficient.
#guard (inline? lang cols 4 (stored "")).isNone
#guard (inline? lang cols 3 (stored ", WITHOUT ROWID")).isNone
#guard (inline? lang cols 4 (stored ", WITHOUT ROWID" ++ stored "")).isNone
#guard (inline? lang [⟨"k", .strict .integer, none, false⟩] 4 (stored ", WITHOUT ROWID")).isNone

end Silmaril.Formats.Sqlite.Schema.Catalog
