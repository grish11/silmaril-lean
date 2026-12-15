module

public import Silmaril.Logic.WhileInstitution.Enriched.Defs
public import Silmaril.Logic.Institution.Faithful

/-! # Agreement of models and conservativity over comparisons -/

public section

namespace Silmaril.Logic.WhileInstitution.Enriched

open CategoryTheory

universe u v w o

variable {P Q : Type w} {N R : Type} {O : Type o}

theorem holds_singleton (M : Model P N O) (p : P) (k : Property) (x : N) :
    M.Holds (.all p k {x}) ↔ x ∈ M.names p k :=
  Set.singleton_subset_iff

/-- No condition is imposed on the target outside the image of the name map. -/
theorem pull_eq (f : P → Q) (g : N → R) (M : Model P N O) (L : Model Q R O)
    (ho : ∀ p, L.outcomes (f p) = M.outcomes p)
    (hn : ∀ p k x, g x ∈ L.names (f p) k ↔ x ∈ M.names p k) :
    L.pull f g = M :=
  congrArg₂ Model.mk (funext ho) (funext fun p => funext fun k => Set.ext (hn p k))

theorem holds_map_of_pull_eq (f : P → Q) (g : N → R) (M : Model P N O) (L : Model Q R O)
    (h : L.pull f g = M) (φ : Sentence P N) : L.Holds (φ.map f g) ↔ M.Holds φ := by
  rw [holds_map, h]

variable {Sign : Type u} [Category.{v} Sign] (P : Sign ⥤ Type w) (N : Sign ⥤ Type) (O : Type o)

/-- Empty name sets extend every comparison assignment in the abstract institution. -/
theorem comparisons_modelExpansive : (comparisons P N O).ModelExpansive :=
  fun _ M => ⟨Model.mk M (fun _ _ => ∅), rfl⟩

/-- Reflection of semantic consequence for comparison sentences over all models. -/
theorem comparisons_faithful : (comparisons P N O).Faithful :=
  (comparisons_modelExpansive P N O).elemExpansive.faithful

end Silmaril.Logic.WhileInstitution.Enriched
