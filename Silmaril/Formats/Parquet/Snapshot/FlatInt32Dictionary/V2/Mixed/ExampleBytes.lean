module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.ExampleBytes

/-! A strict required leaf changes chunk mode between groups. The
second group has two PLAIN pages and no dictionary offset. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Examples

open V2.Examples (fields)

def chunk : Footer.ColumnChunk :=
  ⟨0, ⟨.int32, [0, 3], ["x"], 0, 2, 50, 50, 45, none, none, none, none⟩, none, none, none, none⟩

def group : Footer.RowGroup := ⟨[chunk], 50, 2, none, none⟩

def metadata : Footer.Metadata :=
  ⟨2, schemaElements "s" fields, 3, [V2.Examples.group false, group], none⟩

def plainHeader : List UInt8 :=
  [21, 6, 21, 8, 21, 8, 92, 21, 2, 21, 0, 21, 2, 21, 0, 21, 0, 21, 0, 0, 0]

def columnBytes : List UInt8 :=
  [21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 0, 22, 4, 22, 100, 22, 100, 38, 90, 0]

def groupBytes : List UInt8 :=
  [25, 28, 38, 0, 28] ++ columnBytes ++ [0, 22, 100, 22, 4, 0]

def footer : List UInt8 :=
  [21, 4, 25, 44, 72, 1, 115, 21, 2, 0, 21, 2, 37, 0, 24, 1, 120, 0, 22, 6, 25, 44] ++
    V2.Examples.groupBytes false ++ groupBytes ++ [0]

def source : Bytes :=
  .ofList ([80, 65, 82, 49] ++ V2.Examples.chunkBytes 7 ++ plainHeader ++ [9, 0, 0, 0] ++
    plainHeader ++ [253, 255, 255, 255] ++ footer ++ [90, 0, 0, 0, 80, 65, 82, 49])

def parts : List (Rows fields) := [V2.Examples.part false, [fun _ => some 9, fun _ => some (-3)]]

def limits : Limits :=
  { maxGroups := 2, maxFileRows := 3, maxFileCells := 3, maxFileBytes := 193,
    plain := { groups := { page := ⟨21, 2, {}⟩, maxPageBytes := 4, maxRows := 2 },
               pages := ⟨4, 4, ⟨1, 0⟩, 0⟩ },
    dictionary := { V2.Examples.limits.dictionary with maxRows := 2 } }

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Examples
