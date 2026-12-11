module

public import Silmaril.Apps.Sqlar.Defs
public import Silmaril.Formats.Sqlite.Sqlar.Native.Defs

/-! Messages used by the driver, and the transactional contract for listing
and archive edits. See docs/projects/databases/sqlar-cli.md for the host premises. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar
open Formats.Sqlite.Sqlar

def packet (erase : List String) (put : List (String × Bool)) (write : List String) : Lean.Json :=
  Lean.Json.mkObj [("erase", Lean.toJson erase), ("put", Lean.toJson put),
    ("write", Lean.toJson write)]

def instructions (ms : Archive) : List (String × Bool) :=
  ms.map fun m => (m.name, usePacked m)

def effects (p : Plan) : Lean.Json :=
  packet p.edit.erase (instructions p.edit.put) (p.write.map Member.name)

def stdout (p : Plan) : ByteArray :=
  (String.join (p.lines.map (· ++ "\n"))).toUTF8

/-- Called only after clean EOF and a successful wait on the interpreter. -/
def completedOutput? (p : Plan) (code : UInt32) : Option ByteArray :=
  if code = 0 then some (stdout p) else none

def Input.confirm (i : Input) : Bool := i.edit

/-- DELETE preserves snapshot order. Puts append in source order in the plan.
Compare them in the same name order as SELECT, without sorting the readback. -/
def expected (a : Archive) (e : Edit) : Archive :=
  if e.put.isEmpty then e.apply a else (e.apply a).mergeSort Native.byName

/-- Every live edit waits for this line after returning its new snapshot. -/
def answer (a : Archive) (p : Plan) (seen : Archive) : String :=
  if (expected a p.edit).map Member.row = seen.map Member.row then "commit" else "abort"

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

/-- The interpreter caches these values while emitting the source snapshot.
The file size is the scanned byte count. Directories and links use 0 and -1. -/
structure Source where
  mode : Nat
  mtime : Int
  content : Content
  candidate : ByteArray

def Source.bindRow (s : Source) (name : String) (packed : Bool) : Row :=
  let (size, raw) : Int × Data := match s.content with
    | .file b => (b.size, .blob b)
    | .directory => (0, .null)
    | .link t => (-1, .text t)
  ⟨name, s.mode, s.mtime, size, if packed then .blob s.candidate else raw⟩

abbrev Cache := String → Option Source

/-- The cache still holds the input to each successful source admission. -/
def Cached (cache : Cache) (compress : Bool) (disk : Archive) : Prop :=
  ∀ m ∈ disk, ∃ s, cache m.name = some s ∧
    fromDisk m.name s.mode s.mtime s.content s.candidate compress = .ok m

def bindings (cache : Cache) (puts : List (String × Bool)) : Option (List Row) :=
  puts.mapM fun (k, packed) => (cache k).map fun s => s.bindRow k packed

/-- Logical INSERT OR REPLACE on the sole binary key, before ORDER BY. -/
def replaceRow (rows : List Row) (r : Row) : List Row :=
  rows.filter (fun old => r.name != old.name) ++ [r]

def replay (cache : Cache) (erase : List String) (puts : List (String × Bool))
    (rows : List Row) : Option (List Row) :=
  (bindings cache puts).map fun rs => rs.foldl replaceRow (deleteKeys erase rows)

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
def observeRows {Extra : Type} (db : Database Extra) (committed : List Row)
    (text : ByteArray) (stage : Stage) : Observation Extra :=
  let old := db.archive.map Member.row
  match stage with
  | .rolledBack => ⟨old, db.unrelated, .empty, 1⟩
  | .lostReply yes => ⟨if yes then committed else old, db.unrelated, .empty, 1⟩
  | .outputError n => ⟨committed, db.unrelated, text.extract 0 n, 1⟩
  | .done => ⟨committed, db.unrelated, text, 0⟩

def observe {Extra : Type} (db : Database Extra) (ks : List String)
    (text : ByteArray) (stage : Stage) : Observation Extra :=
  observeRows db (deleteKeys ks (db.archive.map Member.row)) text stage

end Silmaril.Apps.Sqlar
