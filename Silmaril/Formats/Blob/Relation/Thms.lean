module

public import Silmaril.Formats.Blob.Relation.Defs
public import Silmaril.Prelude.Image.Thms

/-! # Introduction, elimination and deterministic image equality -/

@[expose] public section

namespace Silmaril.Blob

universe u v w x y
variable {A : Type u} {S : Type v} {T : Type w} {V : Type x} {W : Type y}
variable {R Q : Format A} [Image S] [Image T] [Silmaril.Image A V] [Silmaril.Image A W]
variable {s : S} {t : T} {v : V} {w : W} {a : A} {b : Blob}

namespace IsFormat

theorem of_images (hs : IsImage s b) (hv : Silmaril.IsImage v a) (h : R a b) :
    IsFormat R s v := ⟨b, a, hs, hv, h⟩

theorem iff_exists : IsFormat R s v ↔ ∃ b a, IsImage s b ∧ Silmaril.IsImage v a ∧ R a b :=
  ⟨fun h => h.witness, mk⟩

theorem mono (h : IsFormat R s v) (f : ∀ a b, R a b → Q a b) : IsFormat Q s v :=
  let ⟨b, a, hs, hv, he⟩ := h.witness
  of_images hs hv (f a b he)

theorem transport (h : IsFormat R s v) (hs : ImageEq s t) (hv : Silmaril.ImageEq A v w) :
    IsFormat R t w :=
  let ⟨b, a, hb, ha, he⟩ := h.witness
  of_images ((hs b).mp hb) ((hv a).mp ha) he

theorem congr (hs : ImageEq s t) (hv : Silmaril.ImageEq A v w) :
    IsFormat R s v ↔ IsFormat R t w :=
  ⟨fun h => h.transport hs hv, fun h => h.transport hs.symm hv.symm⟩

theorem at_images (h : IsFormat R s v) (hs : CanonImage s b) (hv : Silmaril.CanonImage v a) :
    R a b :=
  let ⟨_, _, hb, ha, he⟩ := h.witness
  hs.only hb ▸ hv.only ha ▸ he

/-- Fix just the byte image. The AST witness remains existential. -/
theorem iff_source (hs : CanonImage s b) :
    IsFormat R s v ↔ ∃ a, Silmaril.IsImage v a ∧ R a b :=
  ⟨fun ⟨_, a, hb, ha, he⟩ => ⟨a, ha, hs.only hb ▸ he⟩,
    fun ⟨_, ha, he⟩ => of_images hs.mem ha he⟩

/-- Fix just the AST image. The byte witness remains existential. -/
theorem iff_value (hv : Silmaril.CanonImage v a) :
    IsFormat R s v ↔ ∃ b, IsImage s b ∧ R a b :=
  ⟨fun ⟨b, _, hb, ha, he⟩ => ⟨b, hb, hv.only ha ▸ he⟩,
    fun ⟨_, hb, he⟩ => of_images hb hv.mem he⟩

theorem iff_at (hs : CanonImage s b) (hv : Silmaril.CanonImage v a) :
    IsFormat R s v ↔ R a b :=
  ⟨fun h => h.at_images hs hv, of_images hs.mem hv.mem⟩

theorem iff_canon [BlobLike S] [Silmaril.Canon A V] :
    IsFormat R s v ↔ R (canon A v) (toBlob s) :=
  iff_at (Silmaril.Canon.image s) (Silmaril.Canon.image v)

/-- One byte image determines the value, even for non-deterministic formats. -/
theorem ast_eq [Format.Unambiguous R] [BlobLike S] [Silmaril.Canon A V] [Silmaril.Canon A W]
    (h : IsFormat R s v) (k : IsFormat R s w) : canon A v = canon A w :=
  Format.Unambiguous.unique (iff_canon.mp h) (iff_canon.mp k)

variable [Format.Deterministic R] [BlobLike S] [BlobLike T]

/-- The witnesses have the same AST, even if they came from different carriers. -/
theorem toBlob_eq_of_common (hs : R a (toBlob s)) (ht : R a (toBlob t)) :
    toBlob s = toBlob t := Format.Deterministic.unique hs ht

/-- A shared carrier alone is insufficient. Atomicity identifies the selected ASTs. -/
theorem toBlob_eq [Silmaril.IsAtom A v] (h : IsFormat R s v) (k : IsFormat R t v) :
    toBlob s = toBlob t :=
  let ⟨_, _, _, hv, _⟩ := h.witness
  let ha := Silmaril.IsAtom.canonImage (inferInstanceAs (Silmaril.IsAtom A v)) hv
  toBlob_eq_of_common (h.at_images (Silmaril.Canon.image s) ha) (k.at_images (Silmaril.Canon.image t) ha)

theorem imageEq [Silmaril.IsAtom A v] (h : IsFormat R s v) (k : IsFormat R t v) :
    ImageEq s t :=
  (valEq_iff_canon_eq.mpr (h.toBlob_eq k)).2.2

theorem eq_of_injective [Silmaril.IsAtom A v] {s' : S}
    (h : IsFormat R s v) (k : IsFormat R s' v) (inj : Function.Injective (toBlob (S := S))) :
    s = s' := inj (h.toBlob_eq k)

end IsFormat
end Silmaril.Blob
