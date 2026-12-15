module

public import Silmaril.Logic.WhileInstitution.PwT.Thms
public import Silmaril.Logic.WhileInstitution.Thms

/-! # Equations and refinements between scoped PwT queries -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.PwT

open CategoryTheory Institution
open Institution.Observational (Sentence)
open PwTInstitution (Signature)

variable {S T : Signature}

/-- Use whole queries as programs so each side can select its own thread and filter. -/
abbrev deepPrograms := sentenceFunctor PwTInstitution.Deep.institution
abbrev whilePrograms := sentenceFunctor institution

def encoding : deepPrograms ⟶ 𝟭 Signature ⋙ whilePrograms where
  app _ := ↾embed
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun φ => (translate_embed f φ).symm

def comparisons (O : Type*) :
    Silmaril.Inst.Comorphism (inst deepPrograms O) (inst whilePrograms O) :=
  comorphism O (𝟭 Signature) encoding

/-- Consequence over all assignments of observations to queries. -/
theorem comparisons_faithful (O : Type*) : (comparisons O).Faithful :=
  faithful_of_injective O _ encoding (fun _ => embed_injective)

/-- The first two observations record translation status only. -/
inductive Observation where
  | unsupported
  | supported
  | result (P : Silmaril.Semantics.PwT.Model)

/-- Keep a positive status marker even when there are no admitted results. -/
def tag (K : Set Silmaril.Semantics.PwT.Model) : Set Observation :=
  {o | match o with
    | .unsupported => False
    | .supported => True
    | .result P => P ∈ K}

def observations (M : PwTInstitution.Model S) (q : Query S) : Set Observation :=
  match results M q with
  | none => {.unsupported}
  | some K => tag K

/-- Failure is incomparable with every successful translation, including an empty one. -/
theorem unsupported_incomparable (K : Set Silmaril.Semantics.PwT.Model) :
    ¬ ({.unsupported} ⊆ tag K) ∧ ¬ (tag K ⊆ {.unsupported}) :=
  ⟨fun h => h (Set.mem_singleton _), fun h => by
    have bad := h (show Observation.supported ∈ tag K from trivial)
    cases bad⟩

theorem tag_le_iff (K L : Set Silmaril.Semantics.PwT.Model) : tag K ⊆ tag L ↔ K ⊆ L :=
  ⟨fun h P hp => @h (.result P) hp, fun h o ho => by
    cases o with
    | unsupported | supported => exact ho
    | result P => exact h ho⟩

theorem tag_eq_iff (K L : Set Silmaril.Semantics.PwT.Model) : tag K = tag L ↔ K = L := by
  rw [Set.Subset.antisymm_iff, tag_le_iff, tag_le_iff, Set.Subset.antisymm_iff]

@[simp] theorem observations_embed (M : PwTInstitution.Model S) (φ : PwTInstitution.Deep.Sentence S) :
    observations M (embed φ) = tag (PwTInstitution.Deep.results M φ) := by
  simp [observations]

theorem observations_translate (f : S ⟶ T) (M : PwTInstitution.Model T) (q : Query S) :
    observations M (translate f q) = observations (M.reduct f) q := by
  simp only [observations, results_translate]

/-- For the concrete model, compare the untagged, exact deep result sets. -/
theorem holds_embed_iff (M : PwTInstitution.Model S)
    (φ : Sentence (PwTInstitution.Deep.Sentence S)) :
    Sentence.Holds (observations M) (φ.map embed) ↔
      Sentence.Holds (PwTInstitution.Deep.results M) φ := by
  cases φ <;> simp only [Sentence.map, Sentence.Holds, observations_embed, tag_eq_iff, tag_le_iff]

/-- The same law at the bundled comparison institutions. -/
theorem sat_comparisons_iff (M : PwTInstitution.Model S)
    (φ : Sentence (PwTInstitution.Deep.Sentence S)) :
    ((inst whilePrograms Observation).I.obj S).Sat (observations M)
        ((comparisons Observation).sen S φ) ↔
      ((inst deepPrograms Silmaril.Semantics.PwT.Model).I.obj S).Sat
        (PwTInstitution.Deep.results M) φ :=
  holds_embed_iff M φ

/-- Check both operands before interpreting a comparison as a claim about PwT. -/
def checkComparison : Sentence (Query S) → Option (Sentence (PwTInstitution.Deep.Sentence S))
  | .eq a b => do return .eq (← a.deep?) (← b.deep?)
  | .le a b => do return .le (← a.deep?) (← b.deep?)

theorem deep?_eq_some_iff (q : Query S) (φ : PwTInstitution.Deep.Sentence S) :
    q.deep? = some φ ↔ q = embed φ := by
  cases q
  simp only [Query.deep?, check_eq_some_iff, embed, Query.mk.injEq]

theorem checkComparison_eq_some_iff (ψ : Sentence (Query S))
    (φ : Sentence (PwTInstitution.Deep.Sentence S)) :
    checkComparison ψ = some φ ↔ ψ = φ.map embed := by
  cases ψ <;> cases φ <;>
    simp [checkComparison, Option.bind_eq_some_iff, Sentence.map, deep?_eq_some_iff]

theorem holds_of_checkComparison (M : PwTInstitution.Model S) {ψ : Sentence (Query S)}
    {φ : Sentence (PwTInstitution.Deep.Sentence S)} (h : checkComparison ψ = some φ) :
    Sentence.Holds (observations M) ψ ↔ Sentence.Holds (PwTInstitution.Deep.results M) φ := by
  rw [(checkComparison_eq_some_iff ψ φ).1 h, holds_embed_iff]

end Silmaril.Logic.WhileInstitution.PwT
