module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.File.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.ListViewInt32.Defs

/-! Typed Scan of the bounded [LargeListView layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L633-L651).
Logical slots retain both levels of nullability. Native records keep the
original signed LE64 ranges, sharing, physical child slots and batch boundaries. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32

open Silmaril.Relational V2.LargeListViewInt32
open Arrow.ListInt32 hiding Field

/-- The parent name is the column identity. The child name belongs to
the LargeListView type. Both levels are nullable in the admitted profile. -/
inductive Kind where
  | largeListViewInt32 (childName : String)
  deriving DecidableEq, Repr

/-- Scan supplies the outer Option. A present list can contain nulls. -/
def Value (_ : Kind) : Type := List (Option Int32)

abbrev Observation := Scan.Observation String Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .largeListViewInt32 f.childName)⟩

/-- Compare [tags 26, 25 and 12](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L477)
using the two existing schema injections for ListView and List.
This sum is only for schema comparison. It never converts payloads. -/
abbrev ComparedKind := Kind ⊕ ListViewInt32.ComparedKind

def largeSchema (s : Scan.Schema String Kind) : Scan.Schema String ComparedKind :=
  ⟨s.width, fun i => ((s.kind i).1, .inl (s.kind i).2)⟩

def otherSchema (s : Scan.Schema String ListViewInt32.ComparedKind) : Scan.Schema String ComparedKind :=
  ⟨s.width, fun i => ((s.kind i).1, .inr (s.kind i).2)⟩

def flat (out : File.Observed) : List Stream.Row :=
  out.batches.flatMap fun b => b.decoded.rows

def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- Bind the index and every original block, including hidden ranges
and unused or masked child words. Count visible selections with multiplicity. -/
def Admitted (limits : Stream.Limits) (available : Nat) (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
    File.Within limits available (File.parents out.batches) (File.children out.batches) (File.copies out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.LargeListViewInt32
