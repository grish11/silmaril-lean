module

/-! Typed projections from the stored fields of a C record. -/

@[expose] public section
namespace Silmaril.ByteStruct

/-- One declaration, indexed by its position in the original record. -/
structure ReflectedField (T : Type) where
  name : String
  type : Type
  get : T → type

end Silmaril.ByteStruct
