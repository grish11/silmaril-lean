module

public import Silmaril.Formats.Parquet.Footer.Metadata.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Footer

/-- Physical types in the independent flat footer grammar. -/
inductive FlatType where
  | int32 | byteArray | int64 | float
  deriving DecidableEq

def FlatType.physical : FlatType → PhysicalType
  | .int32 => .int32
  | .byteArray => .byteArray
  | .int64 => .int64
  | .float => .float

@[simp] theorem FlatType.int32_physical : FlatType.int32.physical = .int32 := rfl
@[simp] theorem FlatType.byteArray_physical : FlatType.byteArray.physical = .byteArray := rfl
@[simp] theorem FlatType.int64_physical : FlatType.int64.physical = .int64 := rfl
@[simp] theorem FlatType.float_physical : FlatType.float.physical = .float := rfl

/-- Numeric Type IDs in the Parquet 2.14.0 Thrift IDL. -/
def FlatType.code : FlatType → Int
  | .int32 => 1
  | .byteArray => 6
  | .int64 => 2
  | .float => 4

end Silmaril.Formats.Parquet.Footer
