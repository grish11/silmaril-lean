module

public import Silmaril.Formats.Compression.CodecTable.Category.Defs
public import Mathlib.CategoryTheory.Iso
import Silmaril.Proofs.Formats.Compression.CodecTableCategory

/-! Laws of the category of named extension families: identities and
composition, the faithful base-name functor, exact renamings as exactly the
isomorphisms, and the partial-map poset as the inclusion-on-support morphisms. -/

public section

namespace Silmaril.Formats.Compression.CodecTable

open CategoryTheory

/-- The identity morphism renames along the identity. -/
theorem id_rename (A : NamedFamily) : (𝟙 A : NamedFamily.Hom A A).rename = id := by
  apply Proofs.Formats.Compression.CodecTableCategory.id_rename

/-- Composition composes renamings. -/
theorem comp_rename {A B C : NamedFamily} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : NamedFamily.Hom A C).rename = (g : NamedFamily.Hom B C).rename ∘ (f : NamedFamily.Hom A B).rename := by
  apply Proofs.Formats.Compression.CodecTableCategory.comp_rename

/-- The base-name functor is faithful. -/
theorem names_faithful {A B : NamedFamily} {f g : A ⟶ B} (h : names.map f = names.map g) : f = g := by
  apply Proofs.Formats.Compression.CodecTableCategory.names_faithful; assumption

/-- Identities are exact renamings. -/
theorem exact_id (A : NamedFamily) : (𝟙 A : NamedFamily.Hom A A).Exact := by
  apply Proofs.Formats.Compression.CodecTableCategory.exact_id

/-- Exact renamings compose. -/
theorem exact_comp {A B C : NamedFamily} {f : A ⟶ B} {g : B ⟶ C}
    (hf : (f : NamedFamily.Hom A B).Exact) (hg : (g : NamedFamily.Hom B C).Exact) :
    (f ≫ g : NamedFamily.Hom A C).Exact := by
  apply Proofs.Formats.Compression.CodecTableCategory.exact_comp <;> assumption

/-- Exact renamings are isomorphisms. -/
theorem exact_isIso {A B : NamedFamily} {f : A ⟶ B} (hf : (f : NamedFamily.Hom A B).Exact) : IsIso f := by
  apply Proofs.Formats.Compression.CodecTableCategory.exact_isIso; assumption

/-- Isomorphisms are exact renamings. -/
theorem iso_exact {A B : NamedFamily} (i : A ≅ B) : (i.hom : NamedFamily.Hom A B).Exact := by
  apply Proofs.Formats.Compression.CodecTableCategory.iso_exact

section PMap

variable {K : Type}

/-- Support inclusion preserves identities. -/
theorem inclusion_refl (P : PMap K) : inclusion (le_refl P) = 𝟙 (ofPMap P) := by
  apply Proofs.Formats.Compression.CodecTableCategory.inclusion_refl

/-- Support inclusion preserves composition. -/
theorem inclusion_trans {P Q R : PMap K} (pq : P ≤ Q) (qr : Q ≤ R) :
    inclusion (pq.trans qr) = inclusion pq ≫ inclusion qr := by
  apply Proofs.Formats.Compression.CodecTableCategory.inclusion_trans

/-- Support inclusion renames along the identity on ambient names. -/
theorem inclusion_rename {P Q : PMap K} (le : P ≤ Q) (k : (ofPMap P).Names) :
    ((inclusion le : NamedFamily.Hom _ _).rename k).1 = k.1 := by
  apply Proofs.Formats.Compression.CodecTableCategory.inclusion_rename

/-- A morphism renaming along the identity on ambient names reflects the order: the partial-map poset is exactly the inclusion-on-support morphisms. -/
theorem le_of_inclusion {P Q : PMap K} (f : ofPMap P ⟶ ofPMap Q)
    (along : ∀ k, ((f : NamedFamily.Hom _ _).rename k).1 = k.1) : P ≤ Q := by
  apply Proofs.Formats.Compression.CodecTableCategory.le_of_inclusion; assumption

end PMap

end Silmaril.Formats.Compression.CodecTable
