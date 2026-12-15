module

public import Silmaril.Elf.CAbi.Header.Images.Defs
public import Silmaril.Prelude.Framing.Thms

namespace Silmaril.Proofs.Elf.CAbi.Header.Images
open Silmaril.Elf.CAbi.Header
universe u

public theorem validPrefix_iff {P : Shaped → Prop} {T : Type u} [Blob.Image T] [BlobLike T]
    {f : T} {n : Nat} :
    Blob.ValidPrefix (View P) f n ↔
      ∃ r : Shaped, P r ∧ r.layout.size = n ∧ r.Prefix (Blob.toBlob f) := by
  rw [Blob.validPrefix_iff_segment]
  constructor
  · rintro ⟨bs, hs, ⟨⟨v, hv⟩⟩⟩
    change Blob.ofBytes bs = Blob.ofBytes v.raw.bytes at hv
    have e : bs = v.raw.bytes := by simpa using hv
    subst bs
    have len : v.raw.layout.size = n :=
      (Shaped.encode_length v.raw).symm.trans (Blob.segment?_size hs)
    refine ⟨v.raw, v.property, len, ?_⟩
    unfold Shaped.Prefix Blob.segment
    rw [len, Shaped.out_eq_bytes]
    exact hs
  · rintro ⟨r, hr, rfl, hs⟩
    unfold Shaped.Prefix Blob.segment at hs
    rw [Shaped.out_eq_bytes] at hs
    exact ⟨r.bytes, hs, ⟨⟨⟨r, hr⟩, rfl⟩⟩⟩

end Silmaril.Proofs.Elf.CAbi.Header.Images
