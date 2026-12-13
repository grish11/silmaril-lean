module

public import Silmaril.Prelude.Blob.Defs

/-! # Operations on erased byte strings and facts about their carriers -/

@[expose] public section

namespace Silmaril.Blob

universe u
variable {S : Type u}

noncomputable def length (b : Blob) : Nat := b.out.size

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def zero (n : Nat) : Blob := ofBytes (zeros n)

noncomputable def append (a b : Blob) : Blob := ofBytes (a.out ++ b.out)

noncomputable instance : Append Blob := ⟨append⟩

def concatBytes (bs : List ByteArray) : ByteArray :=
  bs.foldr (· ++ ·) ByteArray.empty

noncomputable def concat (bs : List Blob) : Blob := ofBytes (concatBytes (bs.map Erased.out))

/-- Existence and agreement on length, even when some bytes are unspecified. -/
class HasLen [Image S] (s : S) (n : Nat) : Prop where
  inhabited : HasImage s
  length_eq : ∀ {b : Blob}, IsImage s b → length b = n

end Silmaril.Blob
