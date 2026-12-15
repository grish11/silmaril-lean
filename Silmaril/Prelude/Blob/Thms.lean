module

public import Silmaril.Prelude.Blob.Defs
public import Silmaril.Prelude.Read.Thms
import Init.Data.ByteArray.Lemmas

/-! # Equality and checked reads on concrete representations -/

@[expose] public section

namespace Silmaril.Blob

universe u v
variable {S : Type u} {T : Type v} [Image S] [Image T] [Bytes S] [Bytes T]

/-- It suffices to show that the independently chosen coercion denotes an image. -/
theorem CoeAgrees.of_image {R : Type u} [Image R] [Canon R] [CoeTC R Blob]
    (h : ∀ s : R, IsImage s (CoeTC.coe (β := Blob) s)) : CoeAgrees R :=
  ⟨fun s => (Silmaril.Canon.image s).only (h s)⟩

/-- Certify just the selected cast at this input by proving membership. -/
theorem CoeAgreesAt.of_image {R : Type u} [Image R] [Canon R] (s : R) [CoeT R s Blob]
    (h : IsImage s (s : Blob)) : CoeAgreesAt s :=
  ⟨(Silmaril.Canon.image s).only h⟩

/-- Independent canonical and executable providers certify the same relation. -/
theorem toBlob_eq_ofBytes [BlobLike S] (s : S) : toBlob s = ofBytes (bytes s) :=
  (Bytes.spec s).only (Silmaril.Canon.image s).mem

theorem valEq_iff_bytes_eq (a : S) (b : T) : ValEq a b ↔ bytes a = bytes b :=
  valEq_iff_canon_eq.trans Blob.ofBytes_inj

@[simp] theorem segment?_eq_none (span : Span) (b : ByteArray) :
    segment? span b = none ↔ ¬span.Fits b.size := by
  simp [segment?]

theorem segment?_size {span : Span} {a b : ByteArray} (h : segment? span a = some b) :
    b.size = span.length := by
  unfold segment? at h
  split at h <;> cases h
  simp_all [ByteArray.size_extract, Span.Fits, Span.stop]

theorem segment_at (span : Span) (a b : Blob) :
    (segment span).At a b ↔ segment? span a.out = some b.out :=
  ⟨And.left, fun h => ⟨h, fun _ k => Blob.out_inj (Option.some.inj (k.symm.trans h))⟩⟩

/-- Checking the concrete result suffices to certify an abstract read across carriers. -/
theorem readBoth_segment_iff (span : Span) (a : S) (b : T) :
    ReadBoth (segment span) a b ↔ segment? span (bytes a) = some (bytes b) := by
  rw [ReadBoth, readBoth_iff_at (Bytes.spec a) (Bytes.spec b), segment_at]
  simp

end Silmaril.Blob
