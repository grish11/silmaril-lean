module

public import Silmaril.Prelude.Blob.Operations.Defs
public import Init.Data.Zero

/-! # Concatenation and operation-preserving byte interpretations -/

@[expose] public section

namespace Silmaril.Blob

def empty : Blob := ofBytes ByteArray.empty

instance : EmptyCollection Blob := ⟨empty⟩
instance : One Blob := ⟨empty⟩
noncomputable instance : Mul Blob := ⟨append⟩

universe u

/-- The canonical byte representation of an append is the concatenation. -/
class PreservesAppend (S : Type u) [Image S] [BlobLike S] [Append S] : Prop where
  map_append : ∀ x y : S, toBlob (x ++ y) = toBlob x ++ toBlob y

class PreservesMul (S : Type u) [Image S] [BlobLike S] [Mul S] : Prop where
  map_mul : ∀ x y : S, toBlob (x * y) = toBlob x * toBlob y

class PreservesEmpty (S : Type u) [Image S] [BlobLike S] [EmptyCollection S] : Prop where
  map_empty : toBlob (∅ : S) = empty

class PreservesOne (S : Type u) [Image S] [BlobLike S] [One S] : Prop where
  map_one : toBlob (1 : S) = 1

export PreservesAppend (map_append)
export PreservesMul (map_mul)
export PreservesEmpty (map_empty)
export PreservesOne (map_one)

end Silmaril.Blob
