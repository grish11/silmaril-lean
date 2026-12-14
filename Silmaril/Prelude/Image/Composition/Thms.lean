module

public import Silmaril.Prelude.Image.Composition.Defs

/-! # Composition at a point and along a canonical projection -/

public section

namespace Silmaril.Image.Composes

universe u v w
variable {W : Type w} {R : Type v} {H : Type u} [Image W R] [Image R H] [Image W H]

/-- A canonical intermediate value may itself have any number of images. -/
theorem ofCanon [Canon R H] (e : ∀ h : H, ImageEq W h (canon R h)) : Composes W R H :=
  ⟨fun h b => ⟨fun hb => ⟨_, (Canon.image h).mem, (e h b).1 hb⟩,
    fun ⟨_, hr, hb⟩ => (e h b).2 ((Canon.image h).only hr ▸ hb)⟩⟩

variable [Composes W R H]

theorem ofCanonImage {h : H} {r : R} (c : CanonImage h r) : ImageEq W h r :=
  fun b => (commutes (R := R) h b).trans
    ⟨fun ⟨_, hs, hb⟩ => c.only hs ▸ hb, fun hb => ⟨r, c.mem, hb⟩⟩

theorem hasImage_iff (h : H) :
    HasImage W h ↔ ∃ r : R, IsImage h r ∧ HasImage W r :=
  ⟨fun ⟨b, hb⟩ => ((commutes (R := R) h b).1 hb).imp fun _ hr => ⟨hr.1, b, hr.2⟩,
   fun ⟨r, hr, b, hb⟩ => ⟨b, (commutes (R := R) h b).2 ⟨r, hr, hb⟩⟩⟩

end Silmaril.Image.Composes
