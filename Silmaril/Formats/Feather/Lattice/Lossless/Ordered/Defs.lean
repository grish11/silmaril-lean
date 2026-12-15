module

public import Silmaril.Formats.Feather.Lattice.Lossless.Physical
public import Silmaril.Semantics.Relational.Scan.Defs

/-! A positional row view of the Feather V1 physical relation. This uses the
shared Scan carrier. The schema keeps the legacy stored type, temporal
annotations and categorical dictionary alongside each name. Scalar cells
retain their signed widths and floating-point bits. Text and binary cells
retain their bytes. No name lookup, instant conversion or level projection
is performed. The table preserves row count and physical columns. File
layout, user metadata and padding remain in the wire witness. This view
does not extend the flat Feather version lattice or an IPC writer. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Ordered

open Silmaril.Relational
open V1 V1.Physical

/-- The extra metadata needed to reconstruct a tagged physical column. -/
inductive Feature where
  | fixed
  | variable
  | temporal (metadata : Category.Temporal)
  | category (metadata : Category.Levels) (levels : List (Option ByteArray))
  deriving DecidableEq

def Value : Feature → Type
  | .variable => ByteArray
  | .fixed | .temporal _ | .category _ _ => Fixed.Scalar

abbrev Observation := Scan.Observation (String × ValueType) Value

def feature : Cells → Feature
  | .fixed _ => .fixed
  | .variable _ => .variable
  | .temporal t _ => .temporal t
  | .category m _ levels => .category m levels

/-- For categorical columns the rows carry indices. Levels are schema data
and need not have the same length as the table. -/
def payload : (c : Cells) → List (Option (Value (feature c)))
  | .fixed xs => xs
  | .variable xs => xs
  | .temporal _ xs => xs
  | .category _ xs _ => xs

def restore : (f : Feature) → List (Option (Value f)) → Cells
  | .fixed, xs => .fixed xs
  | .variable, xs => .variable xs
  | .temporal t, xs => .temporal t xs
  | .category m levels, xs => .category m xs levels

def schema (cols : List PhysicalColumn) : Scan.Schema (String × ValueType) Feature :=
  ⟨cols.length, fun i => let c := cols.get i; ((c.name, c.type), feature c.cells)⟩

def Aligned (n : Nat) (cols : List PhysicalColumn) : Prop :=
  ∀ c ∈ cols, (payload c.cells).length = n

/-- Keep the explicit row count even when there are no columns. -/
def ofColumns (n : Nat) (cols : List PhysicalColumn) (h : Aligned n cols) : Observation :=
  Scan.Observation.ofColumns (schema cols)
    ⟨n, fun i => payload (cols.get i).cells, fun i => h _ (List.get_mem cols i)⟩

/-- Transpose the shared rows back to physical columns in positional order. -/
def toColumns (obs : Observation) : List PhysicalColumn :=
  List.ofFn fun i =>
    let label := obs.schema.kind i
    ⟨label.1.1, label.1.2, restore label.2 ((AlignedColumns.ofRows obs.rows).values i)⟩

/-- Compose the independent FEA1 relation on octets with the shared row view. -/
def relation : FormatRelation Observation := fun bytes obs =>
  ∃ result, physicalWireRelation bytes result ∧
    ∃ h : Aligned result.table.numRows result.observation,
      obs = ofColumns result.table.numRows result.observation h

end Silmaril.Formats.Feather.Lattice.Lossless.Ordered
