module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs

/-! An opt-in typed Arrow Map observation. The local admission policy
requires distinct signed keys within each present map. No IPC writer. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow

open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Stream
open Silmaril.Relational

/-- A distinct logical Map kind. No wire dispatch or List substitution. -/
inductive TypeId where
  | map (keysSorted : Bool)
  | struct
  | int32
  deriving Repr, DecidableEq

def key : Field TypeId := .node (some "key") false .int32 []
def value : Field TypeId := .node (some "value") true .int32 []
def entries : Field TypeId := .node (some "entries") false .struct [key, value]
def parent (name : String) : Field TypeId := .node (some name) true (.map false) [entries]
def schema (name : String) : Schema TypeId := ⟨[parent name]⟩

abbrev Groups := List (List Row)
def Unique (row : Row) : Prop := ((row.getD []).map Prod.fst).Nodup
def Admitted (parts : Groups) : Prop := ∀ rs ∈ parts, ∀ row ∈ rs, Unique row

instance decUnique (row : Row) : Decidable (Unique row) := by unfold Unique; infer_instance
instance decAdmitted (parts : Groups) : Decidable (Admitted parts) := by unfold Admitted; infer_instance

/-- Pair types enforce required entries and keys. The outer Option
and the value Option are independent. -/
inductive FitsMap : Field TypeId → Row → Prop where
  | map (name : String) (row : Row) (unique : Unique row) : FitsMap (parent name) row

abbrev MapValue := Events.TypedValue FitsMap

def observation (rs : List Row) : Arrow.RecursiveSchema.Batch.Rows.Observation (List Entry) :=
  ⟨rs.length, rs.map fun row => [row]⟩

theorem rows_fit (name : String) (rs : List Row) (good : ∀ row ∈ rs, Unique row) :
    ∀ cells ∈ (observation rs).rows, List.Forall₂ FitsMap (schema name).fields cells := by
  intro cells mem
  obtain ⟨row, here, rfl⟩ := List.mem_map.mp mem
  exact .cons (.map name row (good row here)) .nil

def batch (name : String) (rs : List Row) (good : ∀ row ∈ rs, Unique row) :=
  Events.ofBatchWith (schema name).fields (observation rs) (rows_fit name rs good)

def batches (name : String) (parts : Groups) (ok : Admitted parts) :=
  parts.attach.map fun rs => batch name rs.val (ok rs.val rs.property)

/-- Source error payloads contain native ordered pairs, including duplicates. -/
inductive Refusal where
  | opening (cause : Failure)
  | reading (cause : Failure) (completed : Groups)
  | closing (cause : Failure) (completed : Groups)
  | closed (completed : Groups)
  | duplicate
  deriving DecidableEq, Repr

abbrev Stream := Arrow.Events.EventStream (Option String) MapValue Refusal

def events (name : String) (parts : Groups) (ok : Admitted parts) : Stream :=
  .ok ⟨Events.signature (schema name).fields, ⟨batches name parts ok, .eos⟩⟩

/-- Only a complete native trace is eligible for logical Map admission. -/
def finish (name : String) (parts : Groups) : Arrow.Events.Termination Failure → Stream
  | .readError e => .error (.reading e parts)
  | .closeError e => .error (.closing e parts)
  | .closed => .error (.closed parts)
  | .eos => if ok : Admitted parts then events name parts ok else .error .duplicate

def read (r : Root) (l : Limits) (src : Bytes) : Stream :=
  match readAll r l src with
  | .error cause => .error (.opening cause)
  | .ok ⟨s, trace⟩ =>
    if one : s.width = 1 then
      let i := Fin.cast one.symm (0 : Fin 1)
      finish (s.kind i).1 (trace.batches.map (·.values i)) trace.termination
    else .error (.opening .shape)

def Exact (input : Stream) (name : String) (parts : Groups) (ok : Admitted parts) : Prop :=
  input = events name parts ok ∧
    input.collect = .ok ⟨⟨Events.signature (schema name).fields,
      (batches name parts ok).flatMap (·.toRows)⟩, .eos⟩

/-- Logical lookup on a unique-key map. Missing and present null are distinct. -/
def find (k : Int32) (xs : List Entry) : Option (Option Int32) :=
  (xs.find? (fun pair => pair.1 == k)).map Prod.snd

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow
