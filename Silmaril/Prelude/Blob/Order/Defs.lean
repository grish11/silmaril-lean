module

public import Silmaril.Prelude.Blob.Algebra.Defs
public import Init.Data.ByteArray.Lex

/-! # Unsigned lexical order on abstract byte strings -/

@[expose] public section

namespace Silmaril.Blob

instance : LT Blob := ⟨fun a b => a.out < b.out⟩
instance : LE Blob := ⟨fun a b => a.out ≤ b.out⟩
noncomputable instance : Ord Blob := ⟨fun a b => compare a.out b.out⟩

end Silmaril.Blob
