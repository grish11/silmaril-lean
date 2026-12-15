module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Defs

/-! Original footer and Compact page accounting, independent of suffix expansion. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd

namespace Layout

export V2Float.Layout (headers definitions)
export Snappy.Layout (suffixes)

/-- The shared comparisons only use the header and page-count budgets.
No codec callback, body cap or aggregate read budget is passed through. -/
def framing (l : Page.Limits) : Snappy.Limits :=
  ⟨⟨{}, ⟨l, 0, 0, 0⟩, 0⟩, ⟨0, 0⟩, 0, 0, 0, 0⟩

abbrev Original (l : Limits) := Snappy.Layout.Original (framing l.column.framing)
abbrev groupsOK (l : Limits) := Snappy.Layout.groupsOK (framing l.column.framing)
abbrev Geometry (l : Limits) := Snappy.Layout.Geometry (framing l.column.framing)
abbrev Certificate (l : Limits) := Snappy.Layout.Certificate (framing l.column.framing)

/-- Additional layout comparison only. The independent chains below identify
the codec and page profile. Passing this check does not validate payloads. -/
def check (l : Limits) (schema : Schema) (bytes : Bytes) : Bool :=
  match Snapshot.check (Failure := Error) l.snapshot bytes with
  | .error _ => false
  | .ok s =>
    match bindLeaves s schema with
    | .error _ => false
    | .ok _ => groupsOK l bytes s.footer.start s.metadata.rowGroups

/-- Header restrictions only. No definition run, frame expansion or lane
length relative to the number of present slots is checked here. -/
def Split (f : Page.Frame) : Prop :=
  f.value.crc = none ∧ ∃ i, f.value.kind = .dataV2 i ∧
    i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.numRows = i.numValues

/-- Declared expanded sizes excluding raw levels. The stored analogue is suffixes. -/
def expandedSuffixes (fs : List Page.Frame) : Nat :=
  (fs.map fun f => match f.value.kind with
    | .dataV2 i => f.value.uncompressedSize - i.definitionBytes
    | _ => 0).sum

end Layout

variable {l : Limits} {r : Root}

/-- Original local chains in every group. The span is positive even when
the header slot counts sum to zero. No successful source read is required. -/
def Origin.Chains (o : Origin l r) : Prop :=
  ∀ g ∈ o.metadata.rowGroups, ∀ c ∈ g.columns,
    c.metadata.codec = 6 ∧ c.metadata.numValues = g.numRows ∧
    c.metadata.dictionaryPageOffset = none ∧ c.metadata.indexPageOffset = none ∧
    ∃ p, Layout.Original l o.bytes o.footer.start c p ∧ ∀ a ∈ p.frames, Layout.Split a

def Origin.Geometry (o : Origin l r) : Prop :=
  Layout.Geometry l o.bytes o.footer.start o.metadata.rowGroups

/-- One ordered, accounted chain per original ordinal. Separation covers
the local chunk spans and their pages within and across groups. -/
def Origin.LocalLayout (o : Origin l r) : Prop :=
  o.Chains ∧ Layout.Certificate l o.bytes o.footer.start o.metadata.rowGroups

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd
