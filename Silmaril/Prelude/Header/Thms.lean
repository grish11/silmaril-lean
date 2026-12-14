module

public import Silmaril.Prelude.Header.Defs
public import Silmaril.Prelude.Image.Thms
public import Silmaril.Prelude.Image.Composition.Thms

/-! # Membership, cardinality and projection of whole-header images -/

@[expose] public section

namespace Silmaril.Header

universe u v w
variable {R : Type u} {H : Type v} [Blob.Image R]
variable [Image R H] [Blob.Image H]

namespace Images

variable [Images R H] [Blob.Canon R]

theorem blob_iff (h : H) (b : Blob) :
    Blob.IsImage h b ↔ ∃ r : R, IsImage h r ∧ b = Blob.toBlob r := by
  apply (commutes (R := R) h b).trans
  exact exists_congr fun r => and_congr_right fun _ => Canon.spec r b

/-- Membership can be tested on the encoded header because encoding is injective. -/
theorem mem_iff [Faithful R] (h : H) (r : R) : IsImage h r ↔ Blob.IsImage h (Blob.toBlob r) :=
  ⟨fun hr => (blob_iff h _).2 ⟨r, hr, rfl⟩,
   fun hb => let ⟨_, hs, e⟩ := (blob_iff (R := R) h _).1 hb
             (Faithful.injective e).symm ▸ hs⟩

theorem hasImage_iff (h : H) : HasImage R h ↔ Blob.HasImage h :=
  ⟨fun ⟨r, hr⟩ => ⟨_, (blob_iff h _).2 ⟨r, hr, rfl⟩⟩,
   fun ⟨b, hb⟩ => ⟨((blob_iff (R := R) h b).1 hb).imp fun _ hr => hr.1⟩⟩

theorem noImage_iff (h : H) : NoImage R h ↔ Blob.NoImage h :=
  ⟨fun hn => ⟨fun b hb => let ⟨r, hr, _⟩ := (blob_iff (R := R) h b).1 hb
                          hn.absent r hr⟩,
   fun hn => ⟨fun r hr => hn.absent _ ((blob_iff h _).2 ⟨r, hr, rfl⟩)⟩⟩

theorem blobAtom {h : H} (ha : IsAtom R h) : Blob.IsAtom h where
  unique x y := by
    obtain ⟨_, hr, rfl⟩ := (blob_iff (R := R) h _).1 x
    obtain ⟨_, hs, rfl⟩ := (blob_iff (R := R) h _).1 y
    exact congrArg Blob.toBlob (ha.unique hr hs)

variable [Faithful R]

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

variable {T : Type w} [Image R T] [Blob.Image T] [Images R T]

/-- Encoding preserves and reflects inclusion, also across different carrier types. -/
theorem inclusion_iff (h : H) (t : T) :
    (∀ r : R, IsImage h r → IsImage t r) ↔ (∀ b, Blob.IsImage h b → Blob.IsImage t b) :=
  ⟨fun f b hb => (commutes (R := R) t b).2
     (((commutes (R := R) h b).1 hb).imp fun r hr => ⟨f r hr.1, hr.2⟩),
   fun f r hr => (mem_iff t r).2 (f _ ((mem_iff h r).1 hr))⟩

theorem imageEq_iff (h : H) (t : T) : ImageEq R h t ↔ Blob.ImageEq h t :=
  ⟨fun e b => ⟨(inclusion_iff h t).1 (fun r => (e r).1) b,
                (inclusion_iff t h).1 (fun r => (e r).2) b⟩,
   fun e r => (mem_iff h r).trans ((e _).trans (mem_iff t r).symm)⟩

end Images

namespace Specific

variable [Canon R H]

/-- Certify an independently implemented canonical blob evaluator. -/
theorem ofBlobEq [Blob.Canon R] [Blob.Canon H] (e : ∀ h : H, Blob.toBlob h = Blob.toBlob (canon R h)) :
    Specific R H where
  commutes h b := by
    simp only [Canon.spec, exists_eq_left]
    exact Iff.of_eq (congrArg (b = ·) (e h))

variable [Specific R H]

theorem image_iff (h : H) (r : R) : IsImage h r ↔ r = project R h := Canon.spec h r

theorem image (h : H) : CanonImage h (project R h) := Canon.image h

/-- Equality of whole image sets needs no singleton byte encoding. -/
theorem blobImageEq (h : H) : Blob.ImageEq h (project R h) :=
  Image.Composes.ofCanonImage (image h)

variable [Blob.Canon R]

theorem blobImage (h : H) : Blob.CanonImage h (Blob.toBlob (project R h)) :=
  (blobImageEq (R := R) h).symm.canonImage (Canon.image _)

/-- Opt-in evaluator. No competing global `Blob.Canon H` instance is installed. -/
@[instance_reducible] def blobCanon : Blob.Canon H :=
  ⟨fun h => Blob.toBlob (project R h), fun h => (blobImage (R := R) h).iff_eq⟩

theorem toBlob_eq [Blob.Canon H] (h : H) : Blob.toBlob h = Blob.toBlob (project R h) :=
  (blobImage (R := R) h).only (Canon.image h).mem

end Specific
end Silmaril.Header
