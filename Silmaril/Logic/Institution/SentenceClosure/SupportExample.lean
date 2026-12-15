module

public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Silmaril.Logic.WhileInstitution.Enriched.Executions.Thms

/-!
# Exact name sets in the positive WHILE institution

At one signature, requiring every name in a set and excluding its complement
specifies the set exactly. Renaming takes the image of each probe separately.
The translated sentence fixes the preimage of the target set, leaving names
outside the range untested.

In models of admitted runs, `.occurs` comes from the structural summary.
It makes no claim about reachability, observed accesses or backend adequacy.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure.SupportExample

open CategoryTheory WhileInstitution
open Enriched (Property Sentence Run ofRuns seqModel)
open Fragments (Positive)

universe u v w o

/-- The complement is taken in the source name type. -/
def exactNames {A : Type w} {B : Type} (p : A) (k : Property) (xs : Set B) :
    Positive (Sentence A B) :=
  .conj (.atom (.all p k xs)) (.atom (.disjoint p k xsᶜ))

variable {Sign : Type u} [Category.{v} Sign] (P : Sign ⥤ Type w) (N : Sign ⥤ Type)
  (O : Type o) {S T : Sign}

theorem sat_exactNames_iff (M : Enriched.Model (P.obj S) (N.obj S) O)
    (p : P.obj S) (k : Property) (xs : Set (N.obj S)) :
    ((positiveSyntax.inst (Enriched.inst P N O)).I.obj S).Sat M (exactNames p k xs) ↔
      M.names p k = xs := by
  change xs ⊆ M.names p k ∧ xsᶜ ⊆ (M.names p k)ᶜ ↔ _
  rw [Set.compl_subset_compl, and_comm, ← Set.Subset.antisymm_iff]

/-- Even when names collide, the exclusion probe uses the image of the complement. -/
theorem map_exactNames (σ : S ⟶ T) (p : P.obj S) (k : Property) (xs : Set (N.obj S)) :
    ((positiveSyntax.inst (Enriched.inst P N O)).I.map σ).sen (exactNames p k xs) =
      .conj (.atom (.all (P.map σ p) k (N.map σ '' xs)))
        (.atom (.disjoint (P.map σ p) k (N.map σ '' xsᶜ))) := rfl

/-- Exactness holds in the reduct along any signature map. -/
theorem sat_map_exactNames_iff (σ : S ⟶ T) (M : Enriched.Model (P.obj T) (N.obj T) O)
    (p : P.obj S) (k : Property) (xs : Set (N.obj S)) :
    let I := (positiveSyntax.inst (Enriched.inst P N O)).I
    (I.obj T).Sat M ((I.map σ).sen (exactNames p k xs)) ↔
      N.map σ ⁻¹' M.names (P.map σ p) k = xs :=
  (((positiveSyntax.inst (Enriched.inst P N O)).I.map σ).sat M (exactNames p k xs)).trans
    (sat_exactNames_iff P N O (M.pull (P.map σ) (N.map σ)) p k xs)

/-- Occurrence in the execution model depends only on the supplied summary. -/
theorem sat_map_occurs_ofRuns_iff {Thread : Type} (σ : S ⟶ T)
    (summary : P.obj T → Support.Summary (N.obj T))
    (runs : P.obj T → Set (Run Thread (N.obj T) O)) (p : P.obj S) (xs : Set (N.obj S)) :
    let I := (positiveSyntax.inst (Enriched.inst P N O)).I
    (I.obj T).Sat (ofRuns summary runs) ((I.map σ).sen (exactNames p .occurs xs)) ↔
      {x | N.map σ x ∈ Support.support (summary (P.map σ p)).accesses} = xs :=
  sat_map_exactNames_iff P N O σ (ofRuns summary runs) p .occurs xs

/-- The target leaf's summary lists an old name for reads and a fresh one for writes.
No compatibility of extension summaries across signatures is assumed. -/
theorem fresh_name {Thread : Type}
    (runs : Silmaril.Semantics.While.Program (Option Bool) UInt8 Unit →
      Set (Run Thread (Option Bool) O)) :
    let D := 𝟭 Type
    let F := Signatures.programs D UInt8 (Signatures.fixed Type Unit)
    let σ : Bool ⟶ Option Bool := ↾some
    let p : F.obj Bool := .atom (.extra ())
    let extra : Unit → Support.Occurrences (Option Bool) :=
      fun _ => fun | .read => [some true] | .write => [none]
    let M := seqModel extra runs
    let I := (positiveSyntax.inst (Enriched.inst F D O)).I
    (I.obj (Option Bool)).Sat M ((I.map σ).sen (exactNames p .occurs {true})) ∧
      none ∈ M.names (F.map σ p) .occurs ∧ none ∉ Set.range (D.map σ) := by
  intro D F σ p extra M I
  refine ⟨(sat_map_occurs_ofRuns_iff F D O σ _ runs p _).2 ?_, .tail _ (.head _), ?_⟩
  · ext b; change some b ∈ [some true, none] ↔ b = true; simp
  · rintro ⟨b, h⟩; cases h

end Silmaril.Logic.Institution.SentenceClosure.SupportExample
