module

import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
meta import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
import SqliteCreate.Session.ImmutableSchema
meta import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs
meta import SqliteCreate.Session.ImmutableSchema

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.SQLite.Relational.Resolved
open Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration

private abbrev lang : Language := ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩
private abbrev cols : Schema.InlinePrimary.Columns :=
  [⟨"a", .strict .integer, none, false⟩, ⟨"v", .strict .text, none, false⟩, ⟨"b", .strict .int, none, false⟩]

private abbrev Terms := Silmaril.SQLite.Relational.Key (Ordered String)

private def single : Terms := ⟨⟨"A", "binary", .desc⟩, []⟩

private def pair : Terms := ⟨⟨"B", "binary", .desc⟩, [⟨"A", "binary", .asc⟩]⟩

private def cause {ε α} (x : Except ε α) : Option ε :=
  match x with | .ok _ => none | .error why => some why

example : cause (resolve 3 "t" cols (.onTable .table pair)) = some .format := by decide +kernel
example : cause (resolve 4 "t"
    [⟨"a", .strict .integer, none, false⟩, ⟨"A", .strict .int, none, false⟩]
    (.onTable .table ⟨⟨"a", "binary", .asc⟩, []⟩)) = some .columns := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .table
    ⟨⟨"z", "binary", .asc⟩, []⟩)) = some .unknownColumn := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .index
    ⟨⟨"b", "binary", .desc⟩, [⟨"B", "binary", .asc⟩, ⟨"a", "binary", .asc⟩]⟩)) =
    some .repeatedColumn := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .table
    ⟨⟨"v", "nocase", .asc⟩, []⟩)) = some .collation := by decide +kernel

-- Breaking a word boundary or accepting a prefix would admit these.
private def fits (xs : List Source.Atom) (s : String) : Bool :=
  (Source.capture xs s.toList).fits false xs

example : fits [.word "PRIMARY", .word "KEY"] "PRIMARYKEY" = false := by decide +kernel
example : fits [.word "STRICT"] "STRICT;" = false := by decide +kernel
example : fits [.ascending] "DESC" = false := by decide +kernel

private abbrev aliasRow : Integrity.SchemaRow :=
  ⟨"table", "t", "t", 2, "CREATE TABLE \"t\"(\"a\" INTEGER, \"v\" TEXT, \"b\" INT, PRIMARY KEY(\"A\" DESC)) STRICT"⟩

example : (checkTable 4 aliasRow cols .table single).isOk = true := by decide +kernel

-- The alias has logical ASC order. That is not evidence of ASC in the source.
private abbrev wrongOrder : Terms := ⟨⟨"A", "binary", .asc⟩, []⟩

example : ¬ CatalogEvidence 4 aliasRow cols (.onTable .table wrongOrder) := by
  have stop : cause (checkTable 4 aliasRow cols .table wrongOrder) = some .source := by decide +kernel
  intro h
  obtain ⟨e, he⟩ := CatalogEvidence.table_iff.mp h
  rw [he] at stop
  cases stop

-- In these stock files the first catalog record belongs to the table.
private def owner (path : System.FilePath) : IO (Nat × Integrity.SchemaRow) := do
  let bad := IO.userError s!"missing table row in {path}"
  let some img := File.parse? ⟨← IO.FS.readBinFile path⟩ | throw bad
  let cur ← IO.ofExcept ((BTree.Rowid.openCursor img 1).mapError reprStr)
  let some (_, recd, _) ← IO.ofExcept (cur.next.mapError reprStr) | throw bad
  let some values := recd.values? img.header.encoding | throw bad
  let some row := Integrity.SchemaRow.ofRecord? values.toList | throw bad
  return (img.header.schemaFormat, row)

private def edits (fmt : Nat) (row : Integrity.SchemaRow) : IO Unit := do
  let check := fun r => cause (checkTable fmt r cols .index pair)
  let nonbinary := { pair with first := { pair.first with collation := "nocase" } }
  for (before, after) in [("\"B\"", "\"b\""), ("\"B\"", "\"v\""),
      ("DESC", "ASC"), ("\"B\" DESC, \"A\"", "\"A\", \"B\" DESC"),
      ("\"t\"", "\"other\""), ("INTEGER", "INT"), ("TEXT", "TEXT NOT NULL"),
      ("INT,", "INT UNIQUE,"), ("TEXT", "TEXT DEFAULT 'q'"), ("DESC", "COLLATE BINARY DESC"),
      ("PRIMARY KEY", "PRIMARYKEY"), (", WITHOUT ROWID", "")] do
    let changed := row.sql.replace before after
    unless changed != row.sql && check { row with sql := changed } == some .source do
      throw (IO.userError s!"edit {before} to {after}")
  for suffix in [" /* comment */", "; DROP TABLE t", String.singleton (Char.ofNat 0)] do
    unless check { row with sql := row.sql ++ suffix } == some .source do
      throw (IO.userError "unconsumed suffix")
  unless check { row with name := "other", tableName := "other" } == some .source &&
      check { row with tableName := "other" } == some .owner &&
      check { row with type := "index" } == some .owner &&
      cause (checkTable fmt row cols.reverse .index pair) == some .source &&
      cause (checkTable fmt row cols .table pair) == some .source &&
      cause (checkTable fmt row cols .index single) == some .source &&
      cause (checkTable fmt row cols .index nonbinary) == some (.structural .collation) &&
      cause (checkTable 3 row cols .index pair) == some (.structural .format) do
    throw (IO.userError "unexpected evidence for edited inputs")
  unless fits [.name "select"] "\"select\"" && !fits [.name "select"] "select" &&
      !fits [.name "a\" DESC"] "\"a\" DESC\"" do throw (IO.userError "unsafe name")

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk path
  for wr in [0,1] do
    let tree : TreeKind := if wr == 0 then .table else .index
    for form in ["inline", "single", "pair"] do
      let name := s!"{form}-{wr}"
      let bad := IO.userError name
      let (fmt, row) ← owner (dir / name)
      unless row.sql == (← IO.FS.readFile (dir / (name ++ ".sql"))) do throw bad
      let (key, t) ← if form == "inline" then do
          unless cause (checkTable fmt row cols tree single) == some .source do throw bad
          let .ok e := Schema.InlinePrimary.elaborate fmt row cols | throw bad
          let r := ofInline e
          pure (r.key, r.table lang)
        else do
          let .error .declaration := Schema.InlinePrimary.elaborate fmt row cols | throw bad
          let .error _ := SqliteSession.ImmutableSchema.parse row.name row.rootPage row.sql | throw bad
          let terms := if form == "single" then single else pair
          let e ← IO.ofExcept ((checkTable fmt row cols tree terms).mapError reprStr)
          unless String.ofList e.trace.chars == row.sql do throw bad
          pure (e.resolution.key, e.resolution.table lang)
      if name == "pair-1" then edits fmt row
      let declared := key.columns.map fun t => (t.value.val, t.direction)
      let expected := if form == "pair" then [(2, Direction.desc), (0, Direction.asc)] else [(0, .desc)]
      unless declared == expected do throw bad
      let some pk := t.primaryKey? | throw bad
      let isAlias := form == "single" && wr == 0
      unless pk.columns.map (fun k => (k.value.val, k.direction)) ==
          (if isAlias then [(0, .asc)] else expected) do throw bad
      match t.layout with
      | .alias _ .ordinary => unless isAlias && t.entries.length == 1 do throw bad
      | .withoutRowid _ => unless wr == 1 && t.entries.length == 1 do throw bad
      | .rowid (some idx) =>
        unless wr == 0 && !isAlias && idx.name t.name == "sqlite_autoindex_t_1" &&
            t.entries.length == 2 do throw bad
      | _ => throw bad
  let (fmt, other) ← owner (dir / "other")
  let fields := cols.map fun c => { c with notNull := c.name == "v" }
  let reversed : Terms := ⟨⟨"a", "binary", .asc⟩, [⟨"b", "binary", .desc⟩]⟩
  let e ← IO.ofExcept ((checkTable fmt other fields .index reversed).mapError reprStr)
  unless other.name == "Other" && String.ofList e.trace.chars == other.sql &&
      e.resolution.key.columns.map (fun k => (k.value.val, k.direction)) ==
        [(0, Direction.asc), (2, Direction.desc)] do throw (IO.userError "mixed spelling")
  let (fmt, repeated) ← owner (dir / "repeated")
  let repeats : Terms := ⟨⟨"b", "binary", .desc⟩, [⟨"B", "binary", .asc⟩, ⟨"a", "binary", .asc⟩]⟩
  unless cause (checkTable fmt repeated cols .index repeats) == some (.structural .repeatedColumn) do
    throw (IO.userError "repeated term")
  let (fmt, conflict) ← owner (dir / "conflict")
  unless cause (checkTable fmt conflict cols .table single) == some .source do
    throw (IO.userError "unsupported conflict policy")
  IO.println "exact catalog witnesses, ordered primary layouts and refusal controls passed"
