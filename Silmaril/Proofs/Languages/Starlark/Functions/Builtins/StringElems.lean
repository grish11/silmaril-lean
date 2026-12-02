module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

theorem stringBytes_exact (text : String) : stringBytes text = text.toUTF8 := rfl

theorem stringByteElements_exact (text : String) :
    stringByteElements text = text.toUTF8.toList := rfl

theorem stringByteLength_eq_bytes (text : String) :
    stringByteLength text = text.utf8ByteSize := by
  exact String.size_toByteArray

theorem stringByteAt_exact (text : String) (index : Nat) :
    stringByteAt text index = (text.toUTF8.toList)[index]? := rfl

theorem stringByteElements_flatten (text : String) :
    List.flatten ((stringByteElements text).map (fun byte => [byte])) =
      stringByteElements text := by
  have flatten_singletons : ∀ bytes : List UInt8,
      List.flatten (bytes.map (fun byte => [byte])) = bytes := by
    intro bytes
    induction bytes with
    | nil => simp
    | cons byte bytes ih => simp [ih]
  exact flatten_singletons _

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
