module

public import Silmaril.Formats.Feather.V2.RunEndInt32.File.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs

/-! Typed Scan of the bounded [RunEndEncoded layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1095-L1128).
Physical runs and batch cuts belong to the native file observation.
Scan compares the expanded nullable values in logical row order. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32

open Silmaril.Relational V2.RunEndInt32
open Arrow.ListInt32 hiding Field

/-- One nullable parent with required signed Int32 run_ends and nullable
signed Int32 values. Both child names and types are fixed by admission. -/
inductive Kind where
  | runEndInt32
  deriving DecidableEq, Repr

def Value (_ : Kind) : Type := Int32

abbrev Observation := Scan.Observation String Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .runEndInt32)⟩

/-- Compare schema tags locally, with no conversion between observations. -/
abbrev ComparedKind := Kind ⊕ (V1.ValueType × Ordered.Feature)

def encodedSchema (s : Scan.Schema String Kind) : Scan.Schema String ComparedKind :=
  ⟨s.width, fun i => ((s.kind i).1, .inl (s.kind i).2)⟩

/-- Retain the name, physical type and feature of the plain Int32 column
used by Primitive.Columns.int32. -/
def plainSchema (name : String) (xs : List (Option Int32)) : Scan.Schema String ComparedKind :=
  let s := Ordered.schema [⟨name, .int32, .fixed (xs.map (Option.map V1.Fixed.Scalar.int32))⟩]
  ⟨s.width, fun i => ((s.kind i).1.1, .inr ((s.kind i).1.2, (s.kind i).2))⟩

def flat (out : File.Observed) : List (Option Int32) :=
  out.batches.flatMap fun b => b.decoded.rows

/-- A null run contributes none at every row of its interval. -/
def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- The original index and ordered blocks bind every native run, complete
masked word and batch cut. Charge logical rows and physical cells separately. -/
def Admitted (limits : Stream.Limits) (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
    V2.ListInt32.File.Budget limits (File.parents out.batches) (File.children out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32
