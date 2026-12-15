module

public import Silmaril.Formats.Feather.V2.MapInt32.File.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.ListInt32.Defs

/-! Typed Scan for one nullable [Map](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L118-L146)
of required signed Int32 keys and nullable signed Int32 values. Logical
slots retain pair order and duplicates. The sorting flag is metadata. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.MapInt32

open Silmaril.Relational V2.MapInt32
open Arrow.ListInt32 hiding Field

/-- The parent name identifies the column. Its nested tag carries
the other three names and the normalized sorting declaration. -/
inductive Kind where
  | mapInt32 (entriesName keyName valueName : String) (keysSorted : Bool)
  deriving DecidableEq, Repr

/-- Scan supplies the outer Option. A present map is an ordered list
of pairs, each with an Int32 key and an optional Int32 value. -/
def Value (_ : Kind) : Type := List Entry

abbrev Observation := Scan.Observation String Value

def schema (f : Field) (width : Nat := 1) : Scan.Schema String Kind :=
  ⟨width, fun _ => (f.name, .mapInt32 f.entriesName f.keyName f.valueName f.keysSorted)⟩

/-- Local schema comparison only. The observation and its value type
are defined solely for Map. -/
inductive NestedKind where
  | map (kind : Kind)
  | list (kind : Lossless.ListInt32.Kind)
  | struct (left right : Arrow.StructInt32.Child)
  deriving DecidableEq, Repr

def mapSchema (s : Scan.Schema String Kind) : Scan.Schema String NestedKind :=
  ⟨s.width, fun i => ((s.kind i).1, .map (s.kind i).2)⟩

def listSchema (f : Arrow.ListInt32.Field) : Scan.Schema String NestedKind :=
  let s := Lossless.ListInt32.schema f
  ⟨s.width, fun i => ((s.kind i).1, .list (s.kind i).2)⟩

def structSchema (f : Arrow.StructInt32.Field) : Scan.Schema String NestedKind :=
  ⟨1, fun _ => (f.name, .struct f.left f.right)⟩

/-- Flatten batch boundaries only. Neither the maps nor their pairs
are reordered, sorted or deduplicated. -/
def flat (out : File.Observed) : List V2.MapInt32.Row :=
  out.batches.flatMap Batch.rows

def columns (out : File.Observed) : Scan.Columns (schema out.field) Value :=
  ⟨(flat out).length, fun _ => flat out, fun _ => rfl⟩

def observe (out : File.Observed) : Observation :=
  .ofColumns (schema out.field) (columns out)

def project (out : File.Observed) (p : Scan.Projection (schema out.field)) : Observation :=
  ⟨p.schema, p.project (columns out).toRows⟩

/-- Independent original index, ordered blocks and cumulative budgets.
All entries count, including those beneath a null parent. -/
def Admitted (limits : Stream.Limits) (input : KBytes) (out : File.Observed) : Prop :=
  ∃ ix : File.Index, Nonempty (File.IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
    List.Forall₂ (File.BlockAt limits.ipc ix.field input) ix.blocks out.batches ∧
    V2.ListInt32.File.Budget limits (File.parents out.batches) (File.entries out.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.MapInt32
