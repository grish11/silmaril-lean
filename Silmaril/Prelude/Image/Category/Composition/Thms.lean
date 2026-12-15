module

public import Silmaril.Prelude.Image.Category.Comparison.Thms

/-! # Interpreting values of an image category through a second relation -/

@[expose] public section

namespace Silmaril.Image

open CategoryTheory

universe u v
variable {R : Type u} {W : Type v} [Image W R]

private theorem post_mono {A B : R → Prop} (h : ∀ r, A r → B r) (w : W) :
    (∃ r, A r ∧ IsImage r w) → ∃ r, B r ∧ IsImage r w :=
  fun ⟨r, hr, hw⟩ => ⟨r, h r hr, hw⟩

/-- Postcomposition transports both inclusions and equality. It need not
reflect them, since the second interpretation can forget distinctions. -/
theorem Mode.post {A B : R → Prop} (m : Mode) (h : ∀ r, m.rel (A r) (B r)) (w : W) :
    m.rel (∃ r, A r ∧ IsImage r w) (∃ r, B r ∧ IsImage r w) := by
  cases m <;> first | exact post_mono h w |
    exact ⟨post_mono (fun r => (h r).1) w, post_mono (fun r => (h r).2) w⟩

namespace ImagesObj

variable {P Q : R → Prop} (V : Type u) [Image V R] (m : Mode)

/-- Apply a possibly partial or multivalued interpretation. The resulting
object keeps the carrier with the composite relation as its selected image. -/
def postcompose : ImagesObj R m P ⥤ ImagesObj V m where
  obj X := ⟨{ carrier := X.obj.carrier, rawImage := @comp V R _ _ X.obj.rawImage },
    fun _ _ _ => trivial⟩
  map f := ObjectProperty.homMk ⟨f.hom.fn, fun x w => m.post (f.hom.respects x) w⟩

theorem postcompose_forget : postcompose (P := P) V m ⋙ forget = forget := rfl

theorem inclusion_postcompose (h : ∀ r, P r → Q r) :
    inclusion h ⋙ postcompose V m = postcompose V m := rfl

theorem weaken_postcompose :
    weaken (P := P) m ⋙ postcompose V m = postcompose V .exact ⋙ weaken m := rfl

/-- If a carrier already has a certified second interpretation, postcomposition
uses exactly its members. -/
theorem postcompose_of (H : Type u) [Image R H] [Image V H] [Composes V R H]
    (ok : ∀ (h : H) (r : R), IsImage h r → P r) (h : H) (v : V) :
    ((postcompose V m).obj (of R m H P ok)).obj.mem h v ↔ IsImage h v :=
  (Composes.commutes (R := R) h v).symm

end ImagesObj
end Silmaril.Image
