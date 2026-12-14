module

public import Silmaril.Prelude.Header.Defs
public import Silmaril.Prelude.Image.Thms

/-! # Membership, cardinality and projection of whole-header images -/

@[expose] public section

namespace Silmaril.Header

universe u v
variable {R : Type u} {H : Type v} [Blob.Image R] [Blob.Canon R] [Faithful R]
variable [Image R H] [Blob.Image H]

namespace Images

variable [Images R H]

theorem blob_iff (h : H) (b : Blob) :
    Blob.IsImage h b ↔ ∃ r : R, IsImage h r ∧ b = Blob.toBlob r := by
  rw [commutes (R := R)]
  exact exists_congr fun r => and_congr_right fun _ => Canon.spec r b

/-- Membership can be tested on the encoded header because encoding is injective. -/
theorem mem_iff (h : H) (r : R) : IsImage h r ↔ Blob.IsImage h (Blob.toBlob r) :=
  ⟨fun hr => (blob_iff h _).2 ⟨r, hr, rfl⟩,
   fun hb => let ⟨_, hs, e⟩ := (blob_iff (R := R) h _).1 hb
             (Faithful.injective e).symm ▸ hs⟩

theorem hasImage_iff (h : H) : HasImage R h ↔ Blob.HasImage h :=
  ⟨fun ⟨r, hr⟩ => ⟨_, (mem_iff h r).1 hr⟩,
   fun ⟨b, hb⟩ => ⟨((blob_iff (R := R) h b).1 hb).imp fun _ hr => hr.1⟩⟩

theorem noImage_iff (h : H) : NoImage R h ↔ Blob.NoImage h :=
  ⟨fun hn => ⟨fun b hb => let ⟨r, hr, _⟩ := (blob_iff (R := R) h b).1 hb
                          hn.absent r hr⟩,
   fun hn => ⟨fun r hr => hn.absent _ ((mem_iff h r).1 hr)⟩⟩

theorem blobAtom {h : H} (ha : IsAtom R h) : Blob.IsAtom h where
  unique x y := by
    obtain ⟨_, hr, rfl⟩ := (blob_iff (R := R) h _).1 x
    obtain ⟨_, hs, rfl⟩ := (blob_iff (R := R) h _).1 y
    exact congrArg Blob.toBlob (ha.unique hr hs)

theorem isAtom_iff (h : H) : IsAtom R h ↔ Blob.IsAtom h :=
  ⟨blobAtom, fun ha => ⟨fun x y =>
    Faithful.injective (ha.unique ((mem_iff h _).1 x) ((mem_iff h _).1 y))⟩⟩

theorem isCanon_iff (h : H) : IsCanon R h ↔ Blob.IsCanon h :=
  ⟨fun c => @IsCanon.mk _ _ _ _ ((hasImage_iff h).1 c.toHasImage) (blobAtom c.toIsAtom),
   fun c => @IsCanon.mk _ _ _ _ ((hasImage_iff h).2 c.toHasImage) ((isAtom_iff h).2 c.toIsAtom)⟩

theorem canonImage_iff (h : H) (r : R) :
    CanonImage h r ↔ Blob.CanonImage h (Blob.toBlob r) :=
  ⟨fun c => ((isCanon_iff h).1 c.isCanon).toIsAtom.canonImage ((mem_iff h r).1 c.mem),
   fun c => ((isCanon_iff h).2 c.isCanon).toIsAtom.canonImage ((mem_iff h r).2 c.mem)⟩

end Images

namespace Specific

variable [Canon R H]

/-- Certify an independently implemented canonical blob evaluator. -/
theorem ofBlobEq [Blob.Canon H] (e : ∀ h : H, Blob.toBlob h = Blob.toBlob (canon R h)) :
    Specific R H where
  commutes h b := by
    simp only [Blob.IsImage, Canon.spec, exists_eq_left]
    exact Iff.of_eq (congrArg (b = ·) (e h))

variable [Specific R H]

theorem image_iff (h : H) (r : R) : IsImage h r ↔ r = project R h := Canon.spec h r

theorem image (h : H) : CanonImage h (project R h) := Canon.image h

theorem blobImage (h : H) : Blob.CanonImage h (Blob.toBlob (project R h)) :=
  (Images.canonImage_iff h _).1 (image h)

/-- Opt-in evaluator. No competing global `Blob.Canon H` instance is installed. -/
@[instance_reducible] def blobCanon : Blob.Canon H :=
  ⟨fun h => Blob.toBlob (project R h), fun h => (blobImage (R := R) h).iff_eq⟩

theorem toBlob_eq [Blob.Canon H] (h : H) : Blob.toBlob h = Blob.toBlob (project R h) :=
  (blobImage (R := R) h).only (Canon.image h).mem

end Specific
end Silmaril.Header
