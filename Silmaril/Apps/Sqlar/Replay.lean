module

public import Silmaril.Apps.Sqlar.Defs

/-! Messages used by the driver, and the transactional contract for listing
and removal. See docs/projects/databases/sqlar-cli.md for the host premises. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar
open Formats.Sqlite.Sqlar

def packet (erase : List String) (put : List (String × Bool)) (write : List String) : Lean.Json :=
  Lean.Json.mkObj [("erase", Lean.toJson erase), ("put", Lean.toJson put),
    ("write", Lean.toJson write)]

def effects (p : Plan) : Lean.Json :=
  packet p.edit.erase (p.edit.put.map fun m => (m.name, usePacked m)) (p.write.map Member.name)

def stdout (p : Plan) : ByteArray :=
  (String.join (p.lines.map (· ++ "\n"))).toUTF8

def Input.confirm (i : Input) : Bool := i.edit && !i.adds

/-- A removal transaction waits for this line after returning its new snapshot. -/
def answer (a : Archive) (p : Plan) (seen : Archive) : String :=
  if (p.edit.apply a).map Member.row = seen.map Member.row then "commit" else "abort"

/-- The key sequence sent to SQLite for this slice. -/
def keys (q : Request) (a : Archive) : List String :=
  if q.op = .remove ∧ ¬q.dryrun then (a.filter (selected q)).map Member.name else []

def lines (q : Request) (a : Archive) : List String :=
  let picked := a.filter (selected q)
  if q.op = .list then picked.map (listing q)
  else if q.dryrun then picked.map fun m => "DELETE " ++ m.name
  else if q.shell then []
  else picked.map fun m => "DELETE " ++ listing q m

/-- One parameterized DELETE on a BINARY name column per key, in wire order.
The order of surviving rows in the snapshot is unchanged. -/
def deleteKeys : List String → List Row → List Row
  | [], rows => rows
  | k :: ks, rows => deleteKeys ks (rows.filter fun r => r.name != k)

def Slice (q : Request) : Prop := q.op = .list ∨ q.op = .remove

/-- Host outcomes for a transaction and the subsequent stdout write. The
lost-reply case records whether the atomic commit actually took effect. -/
inductive Stage where
  | rolledBack
  | lostReply (committed : Bool)
  | outputError (bytes : Nat)
  | done

structure Observation (Extra : Type) where
  rows : List Row
  unrelated : Extra
  out : ByteArray
  status : UInt32

/-- Only caught errors are represented. Stderr diagnostics are host-specific.
The entire SQL transaction precedes stdout. -/
def observe {Extra : Type} (db : Database Extra) (ks : List String)
    (text : ByteArray) (stage : Stage) : Observation Extra :=
  let old := db.archive.map Member.row
  let committed := deleteKeys ks old
  match stage with
  | .rolledBack => ⟨old, db.unrelated, .empty, 1⟩
  | .lostReply yes => ⟨if yes then committed else old, db.unrelated, .empty, 1⟩
  | .outputError n => ⟨committed, db.unrelated, text.extract 0 n, 1⟩
  | .done => ⟨committed, db.unrelated, text, 0⟩

end Silmaril.Apps.Sqlar
