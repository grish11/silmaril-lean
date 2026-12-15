module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.ExampleBytes

/-! Bind the compressed-ID and raw PLAIN example to a strict Compact
footer with absent root repetition and both group size declarations. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Examples

def fields : List FlatScan.Field := [⟨"x", .optional⟩]

def chunk : Footer.ColumnChunk :=
  ⟨0, DictionaryChunk.V2.Snappy.Examples.column true, none, none, none, none⟩

def group : Footer.RowGroup := ⟨[chunk], 89, 8, none, some 93⟩

def metadata : Footer.Metadata := ⟨2, schemaElements "s" fields, 8, [group], none⟩

def columnBytes : List UInt8 :=
  [21, 2, 25, 53, 0, 6, 16, 25, 24, 1, 120, 21, 2, 22, 16, 22, 178, 1, 22, 186, 1, 38, 56, 38, 8, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 178, 1, 22, 16, 54, 186, 1, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 2, 24, 1, 120, 0, 22, 16, 25, 28] ++ groupBytes ++ [0]

def tail : List UInt8 := footer ++ [64, 0, 0, 0, 80, 65, 82, 49]

def source : Bytes := DictionaryChunk.V2.Snappy.Examples.source true tail

def part : Rows fields := DictionaryChunk.V2.Fallback.Examples.slots.map (fun x _ => x)

def limits : Limits :=
  { maxGroups := 1, maxFileRows := 8, maxFileCells := 8, maxFileBytes := 169,
    dictionary := DictionaryChunk.V2.Snappy.Examples.limits }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Examples
