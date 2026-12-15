module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Defs
public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.ExampleBytes

/-! The original PyArrow INT64 chunk [4, 52) and a strict Compact
footer [52, 109). Only the footer and its length are replaced. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples

open Silmaril.Relational

def schema : Schema := ⟨1, fun _ => ("n", .optional)⟩

def chunk : Footer.ColumnChunk :=
  ⟨0, ⟨.int64, [3, 5], ["n"], 0, 6, 48, 48, 4, none, none, none, none⟩, none, none, none, none⟩
def rg : Footer.RowGroup := ⟨[chunk], 48, 6, none, some 48⟩
def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "s", some 1⟩, leaf ("n", .optional)], 6, [rg], none⟩

def columnBytes : List UInt8 :=
  [21, 4, 25, 37, 6, 10, 25, 24, 1, 110, 21, 0, 22, 12, 22, 96, 22, 96, 38, 8, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 96, 22, 12, 54, 96, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 4, 37, 2, 24, 1, 110, 0, 22, 12, 25, 28] ++
    groupBytes ++ [0]

def tail : List UInt8 := footer ++ [57, 0, 0, 0, 80, 65, 82, 49]
def source : Bytes := DeltaPage.V2Packed.Examples.source tail 1 0
def batch : Scan.Columns schema Cell := ⟨6, fun _ => DeltaPage.V2Packed.Examples.slots, fun _ => rfl⟩
def limits : Limits :=
  ⟨{}, ⟨DeltaPage.V2Packed.Examples.framing, 48, 24, 6⟩, DeltaPage.V2Packed.Examples.limits, 6⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Examples
