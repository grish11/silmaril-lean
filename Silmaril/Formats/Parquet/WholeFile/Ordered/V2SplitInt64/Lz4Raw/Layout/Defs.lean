module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Defs

/-! Original footer and Compact page accounting, independent of suffix expansion. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

namespace Layout

export V2Float.Layout (headers definitions)
-- These comparisons inspect original headers and footer declarations only.
-- Chains below supplies the codec and page profile independently.
export Snappy.Layout (suffixes Original groupsOK Geometry Certificate check)
export Zstd.Layout (Split expandedSuffixes)

end Layout

variable {l : Limits} {r : Root}

/-- Original local chains in every group. The span is positive even when
the header slot counts sum to zero. No successful source read is required. -/
def Origin.Chains (o : Origin l r) : Prop :=
  ∀ g ∈ o.metadata.rowGroups, ∀ c ∈ g.columns,
    c.metadata.codec = 7 ∧ c.metadata.numValues = g.numRows ∧
    c.metadata.dictionaryPageOffset = none ∧ c.metadata.indexPageOffset = none ∧
    ∃ p, Layout.Original l o.bytes o.footer.start c p ∧ ∀ a ∈ p.frames, Layout.Split a

def Origin.Geometry (o : Origin l r) : Prop :=
  Layout.Geometry l o.bytes o.footer.start o.metadata.rowGroups

/-- One ordered, accounted chain per original ordinal. Separation covers
the local chunk spans and their pages within and across groups. -/
def Origin.LocalLayout (o : Origin l r) : Prop :=
  o.Chains ∧ Layout.Certificate l o.bytes o.footer.start o.metadata.rowGroups

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw
