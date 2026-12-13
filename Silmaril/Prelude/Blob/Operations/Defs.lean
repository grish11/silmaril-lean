module

public import Silmaril.Prelude.Blob.Defs
import Init.Data.ByteArray.Lemmas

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

/-- Append each chunk to the growing buffer. The right-fold specification
above keeps the empty and cons equations available by reduction. -/
def concatBytesFast (bs : List ByteArray) : ByteArray :=
  bs.foldl (· ++ ·) ByteArray.empty

@[csimp] theorem concatBytes_eq_concatBytesFast : concatBytes = concatBytesFast := by
  letI : Std.Associative (α := ByteArray) (· ++ ·) := ⟨fun _ _ _ => ByteArray.append_assoc⟩
  letI : Std.LawfulIdentity (· ++ ·) ByteArray.empty :=
    { left_id := fun _ => ByteArray.empty_append, right_id := fun _ => ByteArray.append_empty }
  exact funext fun _ => List.foldr_eq_foldl

noncomputable def concat (bs : List Blob) : Blob := ofBytes (concatBytes (bs.map Erased.out))

/-- Existence and agreement on length, even when some bytes are unspecified. -/
class HasLen [Image S] (s : S) (n : Nat) : Prop where
  inhabited : HasImage s
  length_eq : ∀ {b : Blob}, IsImage s b → length b = n

end Silmaril.Blob
