module

public import Silmaril.Logic.WhileInstitution.Defs
public import Silmaril.Logic.Institution.Faithful
import Silmaril.Proofs.Logic.WhileInstitution.Transport

/-! # Comparison, change of programs, and contextual observations -/

public section

namespace Silmaril.Logic.WhileInstitution

open CategoryTheory
open Institution.Observational (Sentence)

universe u v u' v' w o

section Comparison

variable {A B : Type w} {O : Type o}

theorem eq_iff_mutual_le (M : A → Set O) (a b : A) :
    Sentence.Holds M (.eq a b) ↔ Sentence.Holds M (.le a b) ∧ Sentence.Holds M (.le b a) :=
  ⟨fun h => ⟨le_of_eq h, le_of_eq h.symm⟩, fun h => Set.Subset.antisymm h.1 h.2⟩

/-- The satisfaction law for a single program map, even without naturality. -/
theorem holds_map (f : A → B) (N : B → Set O) (φ : Sentence A) :
    Sentence.Holds N (φ.map f) ↔ Sentence.Holds (N ∘ f) φ := by
  cases φ <;> rfl

/-- Pointwise agreement suffices to transfer comparisons to a specified source model. -/
theorem holds_map_of_agreement (f : A → B) (M : A → Set O) (N : B → Set O)
    (h : ∀ p, N (f p) = M p) (φ : Sentence A) :
    Sentence.Holds N (φ.map f) ↔ Sentence.Holds M φ := by
  rw [holds_map, show N ∘ f = M from funext h]

end Comparison

section Translation

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']
  {P : Sign ⥤ Type w} {Q : Sign' ⥤ Type w}
  (O : Type o) (Φ : Sign ⥤ Sign') (encode : P ⟶ Φ ⋙ Q)

/-- Every source assignment extends to the target, taking empty sets off the image. -/
theorem modelExpansive_of_injective (h : ∀ S, Function.Injective (encode.app S)) :
    (comorphism O Φ encode).ModelExpansive :=
  Proofs.Logic.WhileInstitution.modelExpansive_of_injective O Φ encode h

/-- Reflection of consequence over all models, for arbitrary premises. -/
theorem faithful_of_injective (h : ∀ S, Function.Injective (encode.app S)) :
    (comorphism O Φ encode).Faithful :=
  (modelExpansive_of_injective O Φ encode h).elemExpansive.faithful

/-- With one available observation, models can distinguish any two distinct programs. -/
theorem faithful_iff_injective [Nonempty O] :
    (comorphism O Φ encode).Faithful ↔ ∀ S, Function.Injective (encode.app S) :=
  ⟨Proofs.Logic.WhileInstitution.injective_of_faithful O Φ encode,
    faithful_of_injective O Φ encode⟩

end Translation

section Contexts

variable {A C D O : Type*} (run : C → A → Set O) (a b : A)

theorem contextual_le_iff :
    Sentence.Holds (contextual run) (.le a b) ↔ ∀ c, run c a ⊆ run c b :=
  ⟨fun h c o ho => @h (c, o) ho, fun h co ho => h co.1 ho⟩

theorem contextual_eq_iff :
    Sentence.Holds (contextual run) (.eq a b) ↔ ∀ c, run c a = run c b := by
  rw [eq_iff_mutual_le, contextual_le_iff, contextual_le_iff]
  exact ⟨fun h c => Set.Subset.antisymm (h.1 c) (h.2 c),
    fun h => ⟨fun c => le_of_eq (h c), fun c => le_of_eq (h c).symm⟩⟩

/-- If every contextual test factors through the denotation, equal
denotations give identical observations in every context. -/
theorem contextual_eq_of_denote_eq (denote : A → D) (test : C → D → Set O)
    (factor : ∀ c p, run c p = test c (denote p)) (h : denote a = denote b) :
    Sentence.Holds (contextual run) (.eq a b) :=
  (contextual_eq_iff run a b).2 (fun c => by rw [factor, factor, h])

/-- Reflection only needs the tests to distinguish denotations in the image. -/
theorem contextual_eq_iff_of_separates (denote : A → D) (test : C → D → Set O)
    (factor : ∀ c p, run c p = test c (denote p))
    (separates : ∀ p q, (∀ c, test c (denote p) = test c (denote q)) → denote p = denote q) :
    Sentence.Holds (contextual run) (.eq a b) ↔ denote a = denote b :=
  ⟨fun h => separates a b (fun c => by
      rw [← factor, ← factor, (contextual_eq_iff run a b).1 h c]),
    contextual_eq_of_denote_eq run a b denote test factor⟩

end Contexts

end Silmaril.Logic.WhileInstitution
