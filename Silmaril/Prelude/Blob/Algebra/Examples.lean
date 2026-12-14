module

import Silmaril.Prelude.Blob.Algebra.Thms

namespace Silmaril.Blob

example (s : ByteArray) : (s : Blob) = ofBytes s := rfl
example (s : Blob) : CoeTC.coe (β := Blob) s = s := rfl
example {S : Type 1} [Image S] [BlobLike S] : CoeAgrees S := inferInstance
example {S : Type 1} [Image S] [Canon S] (s : S) : ∃ b : Blob, b = toBlob s := by
  letI : BlobLike S := BlobLike.ofCanon
  exact ⟨(s : Blob), rfl⟩

example {S : Type} [Image S] [BlobLike S] [Bytes S] (s : S) :
    (s : Blob) = ofBytes (bytes s) := (coe_eq_toBlob s).trans (toBlob_eq_ofBytes s)

example {S : Type} [Image S] [Canon S] [CoeTC S Blob]
    (h : ∀ s : S, IsImage s (s : Blob)) (s : S) : (s : Blob) = toBlob s :=
  (CoeAgrees.of_image h).coe_eq s

-- An independent coercion gets no automatic certificate.
section
local instance : Coe ByteArray Blob := ⟨fun _ => empty⟩

example (s : ByteArray) : (s : Blob) = empty := rfl
example : ¬ CoeAgrees ByteArray := by
  fail_if_success have : CoeAgrees ByteArray := inferInstance
  intro h
  exact (by decide : ByteArray.empty ≠ ⟨#[1]⟩) (ofBytes_inj.mp (h.coe_eq ⟨#[1]⟩))
end

end Silmaril.Blob
