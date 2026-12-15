module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.ExampleBytes

/-! Keep the original optional PyArrow chunk. Supply a strict Compact
footer with no repetition on the root and both group size declarations. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Examples

def fields : List FlatScan.Field := [⟨"x", .optional⟩]

def chunk : Footer.ColumnChunk :=
  ⟨0, DictionaryChunk.V2.Fallback.Examples.column, none, none, none, none⟩

def group : Footer.RowGroup := ⟨[chunk], 89, 8, none, some 89⟩

def metadata : Footer.Metadata := ⟨2, schemaElements "s" fields, 8, [group], none⟩

def columnBytes : List UInt8 :=
  [21, 2, 25, 53, 0, 6, 16, 25, 24, 1, 120, 21, 0, 22, 16, 22, 178, 1, 22, 178, 1, 38, 52, 38, 8, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 178, 1, 22, 16, 54, 178, 1, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 2, 24, 1, 120, 0, 22, 16, 25, 28] ++ groupBytes ++ [0]

def tail : List UInt8 := footer ++ [64, 0, 0, 0, 80, 65, 82, 49]

def source : Bytes := DictionaryChunk.V2.Fallback.Examples.source tail

def part : Rows fields := DictionaryChunk.V2.Fallback.Examples.slots.map (fun x _ => x)

def limits : Limits :=
  { maxGroups := 1, maxFileRows := 8, maxFileCells := 8, maxFileBytes := 165,
    dictionary := DictionaryChunk.V2.Fallback.Examples.limits }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Examples
