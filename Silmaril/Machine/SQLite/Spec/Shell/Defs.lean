module

public import Silmaril.Formats.Sqlite.Defs
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Language.Defs
public import Mathlib.Data.Set.Operations

/-! Ordered observations of a single shell session. The profile supplies its
own statement language. No parser, interpreter, renderer or VFS is assumed. -/

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (TransactionStatement)

/-- Use `Empty` to exclude shell commands. An unparsed frame retains its source. -/
inductive Action (Sql : Type) (Cmd : Type := Empty) where
  | sql (stmt : Sql)
  | transaction (stmt : TransactionStatement)
  | savepoint (name : String)
  | rollbackTo (name : String)
  | release (name : String)
  | command (cmd : Cmd)
  | unparsed
  deriving DecidableEq

structure Frame (Sql : Type) (Cmd : Type := Empty) where
  source : String
  action : Action Sql Cmd
  deriving DecidableEq

variable {Sql Cmd : Type}

/-- Apply to a whole dispatched frame. The parse error belongs in the reply. -/
def Frame.ofParse {ε : Type} (source : String) (parsed : Except ε (Action Sql Cmd)) :
    Frame Sql Cmd :=
  ⟨source, parsed.toOption.getD .unparsed⟩

/-- Ordered column labels are available even when there are no rows. -/
inductive Result where
  | rows (columns : List String) (rows : List (List Value))
  | schema
  | changed (count : Nat)
  | control
  | command
  deriving DecidableEq

/-- The boundary reporting an error. No SQLite extended result code is inferred. -/
inductive Origin where
  | input | admission | parse | execution | publication | output | session
  deriving DecidableEq

structure Diagnostic where
  origin : Origin
  message : String
  deriving DecidableEq

abbrev Reply := Except Diagnostic Result

inductive Stream where
  | stdout | stderr
  deriving DecidableEq

/-- Semantic events and actual process output share one order. A skipped
frame needs no dispatch. EOF means exhaustion of the logical input. -/
inductive Observation (Sql : Type) (Cmd : Type := Empty) where
  | request (id : Nat) (frame : Frame Sql Cmd)
  | reply (id : Nat) (outcome : Reply)
  | diagnostic (error : Diagnostic)
  | render (id : Option Nat) (stream : Stream) (bytes : Bytes)
  | eof
  | exit (code : UInt32)

inductive ProcessEvent where
  | chunk (stream : Stream) (bytes : Bytes)
  | exit (code : UInt32)
  deriving DecidableEq

def Observation.process? : Observation Sql Cmd → Option ProcessEvent
  | .render _ stream bytes => some (.chunk stream bytes)
  | .exit code => some (.exit code)
  | _ => none

abbrev Trace (Sql : Type) (Cmd : Type := Empty) := List (Observation Sql Cmd)
abbrev TraceSet (Sql : Type) (Cmd : Type := Empty) := Set (Trace Sql Cmd)

/-- An adapter maps its private events to `none`. Surviving events keep their order. -/
def project {E : Type} (view : E → Option (Observation Sql Cmd)) (log : List E) :
    Trace Sql Cmd := log.filterMap view

def Trace.process (tr : Trace Sql Cmd) : List ProcessEvent :=
  tr.filterMap Observation.process?

/-- Possibility semantics. Several concrete logs may have the same observations. -/
def projectSet {E : Type} (view : E → Option (Observation Sql Cmd)) (logs : Set (List E)) :
    TraceSet Sql Cmd := project view '' logs

end Silmaril.Machine.SQLite.Spec.Shell
