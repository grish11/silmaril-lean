module

public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Silmaril.Logic.WhileInstitution.Programs.Thms

/-!
# Positive comparisons of WHILE programs

Models of the comparison institutions are arbitrary assignments of observation
sets to programs. Inclusion and renaming transport a positive formula forward and
restrict a model by precomposition. Agreement with a particular execution
semantics or adequacy for a backend requires a separate proof.

At a fixed signature, `includeSeq_modelExpansive` gives every sequential
model a parallel extension. In `collapse_guards`, a subsequent renaming
identifies two loops. Validity after both translations need not imply validity
over all source models.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure.WhileExample

open CategoryTheory WhileInstitution Silmaril.Semantics.While.Syntax
open Fragments (Positive)
open Observational (Sentence)

universe u v a g o

/-- Both directions of refinement in a single positive sentence. -/
def mutualRefinement {α : Type a} {γ : Type g} (p q : Cmd α γ) :
    Positive (Sentence (Cmd α γ)) :=
  .conj (.atom (.le p q)) (.atom (.le q p))

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)
  (O : Type o) {S T : Sign}

/-- Include sequential programs in parallel syntax, then rename both alphabets. -/
def includeAndRename (σ : S ⟶ T) :
    (positiveSyntax.inst (seqInst A G O)).I.obj S ⟶
      (positiveSyntax.inst (parInst A G O)).I.obj T :=
  (positiveSyntax.coHom (includeSeqComorphism A G O)).ρ.app S ≫
    (positiveSyntax.inst (parInst A G O)).I.map σ

/-- The transported conjunction holds exactly when the reduct equates the two programs. -/
theorem transport_mutual_iff (σ : S ⟶ T) (N : Model (parPrograms A G) O T)
    (p q : Cmd (A.obj S) (G.obj S)) :
    ((positiveSyntax.inst (parInst A G O)).I.obj T).Sat N
        ((includeAndRename A G O σ).sen (mutualRefinement p q)) ↔
      ((positiveSyntax.inst (seqInst A G O)).I.obj S).Sat
        ((includeAndRename A G O σ).mod.obj N) (.atom (.eq p q)) :=
  ((includeAndRename A G O σ).sat N (mutualRefinement p q)).trans
    (eq_iff_mutual_le _ p q).symm

/-- The conjunction of two successive refinements entails the direct refinement. -/
theorem refinement_trans (p q r : Cmd (A.obj S) (G.obj S)) :
    positiveLE ((seqInst A G O).I.obj S)
      (.conj (.atom (.le p q)) (.atom (.le q r))) (.atom (.le p r)) :=
  fun _ h => Set.Subset.trans h.1 h.2

/-- Collapsing the guard names makes the comparison true in every target model.
The source model assigning each tree its own singleton observation separates the loops. -/
theorem collapse_guards :
    let D := 𝟭 Type
    let O := Cmd Bool Bool
    let σ : Bool ⟶ Unit := ↾(fun _ => ())
    let p : O := .whileDo false (.atom true)
    let q : O := .whileDo true (.atom true)
    (∀ N : Model (parPrograms D D) O Unit,
      ((positiveSyntax.inst (parInst D D O)).I.obj Unit).Sat N
        ((includeAndRename D D O σ).sen (mutualRefinement p q))) ∧
    ¬ ((positiveSyntax.inst (seqInst D D O)).I.obj Bool).Sat
      (fun t : O => {t}) (mutualRefinement p q) := by
  intro D O σ p q
  refine ⟨fun N => (transport_mutual_iff D D O σ N p q).2 rfl, fun h => ?_⟩
  exact Bool.false_ne_true (Cmd.whileDo.inj (show p = q from h.1 (Set.mem_singleton p))).1

end Silmaril.Logic.Institution.SentenceClosure.WhileExample
