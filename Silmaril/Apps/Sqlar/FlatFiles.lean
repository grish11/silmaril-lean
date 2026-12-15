module

public import Silmaril.Apps.Sqlar.OneFile

/-! Flat regular files in the adapter's install loop. Progress and process
observations are supplied by the host contract. -/

@[expose] public section
namespace Silmaril.Apps.Sqlar.FlatFiles
open Formats.Sqlite.Sqlar OneFile

structure Result where
  fs : Vfs
  out : ByteArray
  status : UInt32

/-- No reply means a transport or wait error. A byte count denotes a caught
stdout error (including flush). Neither stage has further install effects. -/
def report (fs : Vfs) (p : Plan) (reply : Option UInt32) (outputError : Option Nat) : Result :=
  match reply.bind (completedOutput? p) with
  | none => ⟨fs, .empty, 1⟩
  | some text => match outputError with
    | some n => ⟨fs, text.extract 0 n, 1⟩
    | none => ⟨fs, text, 0⟩

def regular (ms : Archive) : Prop :=
  ∀ m ∈ ms, Flat m.name ∧ ∃ b, m.content = .file b

def linkKey (old : Cache) (k : String) : Bool :=
  match old k with
  | some ⟨_, _, .link _, _⟩ => true
  | _ => false

/-- Stable sorting on the Boolean "cached data is text". -/
def order (old : Cache) (ks : List String) : List String :=
  ks.filter (fun k => !linkKey old k) ++ ks.filter (linkKey old)

def free (fs : Vfs) (reserved ks : List String) : Bool :=
  ks.all fun k => (fs k).isNone && !reserved.contains k

/-- Facts derived from the admitted archive and live extraction plan. -/
structure Ready (old : Cache) (p : Plan) : Prop where
  packetEq : effects p = packet [] [] (p.write.map Member.name)
  unique : (p.write.map Member.name).Nodup
  ordered : order old (p.write.map Member.name) = p.write.map Member.name
  files : ∀ m ∈ p.write, Flat m.name ∧ ∃ b packed, m.content = .file b ∧
    old m.name = some ⟨m.row.mode, m.row.mtime, .file b, packed⟩

abbrev Visit := String × Progress

/-- Visit predecessors at full progress and the first stopping key at the
supplied progress. This ordering rule is shared with directory creation. -/
def visitsUntil {α : Type} (full : α) : List String → Option (String × α) → List (String × α)
  | [], _ => []
  | k :: ks, stop =>
    match stop with
    | some (name, stage) =>
      if name = k then [(k, stage)] else (k, full) :: visitsUntil full ks stop
    | none => (k, full) :: visitsUntil full ks none

/-- An installed file can still fail on close. -/
def visits : List String → Option Visit → List Visit := visitsUntil .installed

def schedule (old : Cache) (fs : Vfs) (reserved : List String) (p : Plan)
    (stop : Option Visit) : List Visit :=
  let ks := p.write.map Member.name
  if free fs reserved ks then visits (order old ks) stop else []

def run (old : Cache) (reserved : List String) (fs : Vfs) (log : List Visit) : Vfs :=
  log.foldl (fun acc (k, stage) => applyAt acc k (trace old acc reserved k stage)) fs

def installed (ms : Archive) : List Visit :=
  ms.map fun m => (m.name, .installed)

/-- Observe the current file under the same progress contract as OneFile. -/
def visible (m : Member) (b : ByteArray) : Progress → Option Node
  | .beforeCreate => none
  | .writeError n => some ⟨.file (b.extract 0 n), some 384, none⟩
  | .chmodError => some ⟨.file b, some 384, none⟩
  | .timeError => some ⟨.file b, some (m.row.mode % 512), none⟩
  | .installed => some m.node

end Silmaril.Apps.Sqlar.FlatFiles
