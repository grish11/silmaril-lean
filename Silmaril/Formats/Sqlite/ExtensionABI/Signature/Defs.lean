module

/-! # SQLite extension callback declarations -/

@[expose] public section
namespace Silmaril.SqliteABI.ExtensionABI

/-- Stock C types. Parameter types include qualifiers, typedefs and nested
function pointers. An empty parameter list means `(void)`. -/
structure Signature where
  result : String
  parameters : List String
  variadic : Bool := false
  deriving DecidableEq, Repr

/-- An abstract C declarator suitable for a compiler type-compatibility check. -/
def Signature.cType (s : Signature) : String :=
  let args := s.parameters ++ if s.variadic then ["..."] else []
  let params := if args.isEmpty then "void" else String.intercalate ", " args
  s.result ++ " (*)(" ++ params ++ ")"

/-- One named slot in declaration order. -/
structure Slot where
  name : String
  signature : Signature
  deriving DecidableEq, Repr

end Silmaril.SqliteABI.ExtensionABI
