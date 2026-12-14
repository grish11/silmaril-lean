module

public import Silmaril.Formats.Parquet.Footer.Metadata.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer

/-- Physical types interpreted by the flat mixed PLAIN relation. -/
inductive FlatType where
  | int32 | byteArray
  deriving DecidableEq

def FlatType.physical : FlatType → PhysicalType
  | .int32 => .int32
  | .byteArray => .byteArray

@[simp] theorem FlatType.int32_physical : FlatType.int32.physical = .int32 := rfl
@[simp] theorem FlatType.byteArray_physical : FlatType.byteArray.physical = .byteArray := rfl

/-- Numeric Type IDs in the Parquet 2.14.0 Thrift IDL. -/
def FlatType.code : FlatType → Int
  | .int32 => 1
  | .byteArray => 6

end Silmaril.Formats.Parquet.Footer
