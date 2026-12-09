module

import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-!
# Executable SELECT-WHERE examples and pinned SQLite oracle data

The examples are kernel-computed Lean evaluations, not calls to the native
`sqlite3` CLI.  The `pinnedOracle3541*` values record the intended SQLite
3.54.1 comparison points for later catalog/parser/profile integration.
-/

namespace Silmaril.SQLite.Relational.SelectWhere.Examples

open Silmaril.SQLite.Relational (SqlValue Text)
open Silmaril.SQLite.Relational.SelectWhere

private abbrev int (n : Int) : SqlValue := .integer (Int64.ofInt n)
private abbrev txt (s : String) : SqlValue := .text (Text.utf8 s)
private abbrev nul : SqlValue := .null

private abbrev c0_3 : Fin 3 := ⟨0, by decide⟩
private abbrev c1_3 : Fin 3 := ⟨1, by decide⟩
private abbrev c2_3 : Fin 3 := ⟨2, by decide⟩

/--
A single-table profile query:

```sql
SELECT typeof(a) AS ty, ifnull(b, 7) AS b0, length(c) AS clen
FROM t
WHERE a = 2;
```
-/
private def singleQuery : Select1 3 where
  labels := ["ty", "b0", "clen"]
  projection := [
    .typeof1 (.col c0_3),
    .ifnull2 (.col c1_3) (.lit (int 7)),
    .length1 (.col c2_3)
  ]
  predicate := .eq (.col c0_3) (.lit (int 2))

private def singleRows : List (List SqlValue) := [
  [int 1, nul, txt "abc"],
  [int 2, nul, txt "xyz"],
  [int 2, int 99, txt "qq"]
]

private def singleExpectedRows : List (List SqlValue) := [
  [txt "integer", int 7, int 3],
  [txt "integer", int 99, int 2]
]

example : evalSelect1 sqlite3541Profile singleQuery singleRows =
    .ok (Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows) := rfl

example : evalSelectN sqlite3541Profile (lift1N singleQuery) (singleRows.map fun row => [row]) =
    evalSelect1 sqlite3541Profile singleQuery singleRows :=
  eval_lift1N sqlite3541Profile singleQuery singleRows

/-- A completed success is observable as an answer. -/
example : Full.success (Result.toFull (evalSelect1 sqlite3541Profile singleQuery singleRows)) =
    some (Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows) := rfl

/-- A prefix is not a completed success. -/
example : Full.success (.prefix ["ty"] [[txt "integer"]]) = none := rfl

/-- A zero-row success is distinct from a one-row success containing SQL NULL. -/
example : Answer.ofRows ["x"] [] ≠ Answer.ofRows ["x"] [[nul]] :=
  zeroRows_ne_oneNullRow ["x"]

private abbrev l0 : Fin 1 := ⟨0, by decide⟩
private abbrev r0 : Fin 2 := ⟨0, by decide⟩
private abbrev r1 : Fin 2 := ⟨1, by decide⟩

/--
A two-table query with duplicate-preserving bag semantics:

```sql
SELECT l.id AS id, r.name AS name
FROM l, r
WHERE l.id = r.id;
```
-/
private def twoTableQuery : Select2 1 2 where
  labels := ["id", "name"]
  projection := [.col (.inl l0), .col (.inr r1)]
  predicate := .eq (.col (.inl l0)) (.col (.inr r0))

private def leftRows : List (List SqlValue) := [[int 1], [int 2], [int 2]]
private def rightRows : List (List SqlValue) := [[int 2, txt "two"], [int 3, txt "three"], [int 2, txt "deux"]]

private def twoTableExpectedRows : List (List SqlValue) := [
  [int 2, txt "two"],
  [int 2, txt "deux"],
  [int 2, txt "two"],
  [int 2, txt "deux"]
]

example : evalSelect2 sqlite3541Profile twoTableQuery leftRows rightRows =
    .ok (Answer.ofRows ["id", "name"] twoTableExpectedRows) := rfl

example : evalSelectN sqlite3541Profile (lift2N twoTableQuery) (productRows2 leftRows rightRows) =
    evalSelect2 sqlite3541Profile twoTableQuery leftRows rightRows :=
  eval_lift2N sqlite3541Profile twoTableQuery leftRows rightRows

/-- A pinned, standard-informed oracle record for future parser/catalog wiring.
`observedRows` records one CLI sequence; `answer` is the semantic observation.
For unordered SELECTs, use `answer.rows`, not `observedRows`, in the theorem. -/
structure PinnedOracle where
  sqliteVersion : String
  sql : String
  observedRows : List (List SqlValue)
  answer : Answer

/-- SQLite 3.54.1 oracle for `singleQuery`, with `.mode quote`-style row data
transcribed into semantic values. -/
def pinnedOracle3541Single : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "CREATE TABLE t(a,b,c); INSERT INTO t VALUES (1,NULL,'abc'),(2,NULL,'xyz'),(2,99,'qq'); SELECT typeof(a), ifnull(b,7), length(c) FROM t WHERE a=2;"
  observedRows := singleExpectedRows
  answer := Answer.ofRows ["ty", "b0", "clen"] singleExpectedRows

/-- SQLite 3.54.1 oracle for the two-table duplicate example. No ORDER BY is
claimed; `observedRows` is the sequence produced by the hash-checked 3.54.1 CLI
in this fixture, while `answer` is the duplicate-preserving bag. -/
def pinnedOracle3541TwoTable : PinnedOracle where
  sqliteVersion := "3.54.1"
  sql := "CREATE TABLE l(id); CREATE TABLE r(id,name); INSERT INTO l VALUES (1),(2),(2); INSERT INTO r VALUES (2,'two'),(3,'three'),(2,'deux'); SELECT l.id, r.name FROM l, r WHERE l.id=r.id;"
  observedRows := [[int 2, txt "deux"], [int 2, txt "two"], [int 2, txt "deux"], [int 2, txt "two"]]
  answer := Answer.ofRows ["id", "name"] twoTableExpectedRows

end Silmaril.SQLite.Relational.SelectWhere.Examples
