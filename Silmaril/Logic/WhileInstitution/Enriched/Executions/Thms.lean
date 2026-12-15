module

public import Silmaril.Logic.WhileInstitution.Enriched.Executions.Defs
public import Silmaril.Logic.WhileInstitution.Enriched.Thms
public import Silmaril.Logic.WhileInstitution.Signatures.Defs
import Silmaril.Logic.WhileInstitution.Effects.Thms
import Silmaril.Logic.WhileInstitution.Support.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Enriched.Executions.Transport

/-! # Transport and conditional consequences in models of admitted runs -/

public section

namespace Silmaril.Logic.WhileInstitution.Enriched

open CategoryTheory Silmaril.Semantics.While

universe u a w v e o
variable {P Q : Type w} {T N R : Type} {O : Type o}

/-- A sufficient condition for reduction to recover the chosen source model.
Equality of run sets requires both preservation and reflection of admitted observations. -/
theorem ofRuns_pull (f : P → Q) (g : N → R) (hg : Function.Injective g)
    (s : P → Support.Summary N) (s' : Q → Support.Summary R)
    (runs : P → Set (Run T N O)) (runs' : Q → Set (Run T R O))
    (hs : ∀ p, s' (f p) = (s p).map g)
    (hr : ∀ p, runs' (f p) = Run.rename g '' runs p) :
    (ofRuns s' runs').pull f g = ofRuns s runs :=
  Proofs.Logic.WhileInstitution.Enriched.ofRuns_pull f g hg s s' runs runs' hs hr

section Signatures

variable {Sign : Type u} [Category.{a} Sign]
  (I : Sign ⥤ Type) (V : Type v) (X : Sign ⥤ Type e) {S S' : Sign} (σ : S ⟶ S')
  (hg : Function.Injective (I.map σ))
  (extra : X.obj S → Support.Occurrences (I.obj S))
  (extra' : X.obj S' → Support.Occurrences (I.obj S'))
  (he : ∀ b, extra' (X.map σ b) = Support.rename (I.map σ) (extra b))

include hg he

theorem seqModel_reduct
    (runs : Program (I.obj S) V (X.obj S) → Set (Run T (I.obj S) O))
    (runs' : Program (I.obj S') V (X.obj S') → Set (Run T (I.obj S') O))
    (hr : ∀ p, runs' ((Signatures.programs I V X).map σ p) = Run.rename (I.map σ) '' runs p) :
    (plain (Signatures.programs I V X) I O).reduct σ (seqModel extra' runs') =
      seqModel extra runs :=
  ofRuns_pull _ _ hg _ _ runs runs' (Support.summarize_map _ _ extra extra' he) hr

theorem parModel_reduct
    (runs : PProgram (I.obj S) V (X.obj S) → Set (Run T (I.obj S) O))
    (runs' : PProgram (I.obj S') V (X.obj S') → Set (Run T (I.obj S') O))
    (hr : ∀ p, runs' ((Signatures.parallelPrograms I V X).map σ p) =
      Run.rename (I.map σ) '' runs p) :
    (plain (Signatures.parallelPrograms I V X) I O).reduct σ (parModel extra' runs') =
      parModel extra runs :=
  ofRuns_pull _ _ hg _ _ runs runs' (Support.summarizePar_map _ _ extra extra' he) hr

end Signatures

variable (s : P → Support.Summary N) (runs : P → Set (Run T N O)) (p : P)

/-- A coherence law for all models obtained from summaries and runs. -/
theorem occurs_eq :
    (ofRuns s runs).names p .occurs =
      (ofRuns s runs).names p (.syntactic .read) ∪ (ofRuns s runs).names p (.syntactic .write) :=
  Set.ext (Support.mem_support (s p).accesses)

/-- Must is vacuous when there are no runs. -/
theorem all_may_of_all_must (hne : (runs p).Nonempty) (k : Effects.Kind) (xs : Set N)
    (hm : (ofRuns s runs).Holds (.all p (.must k) xs)) :
    (ofRuns s runs).Holds (.all p (.may k) xs) :=
  fun _ hx => Effects.must_implies_may hne (hm hx)

/-- The backend must account for concurrent pairs at explicit forks. -/
theorem disjoint_mayRace_of_disjoint_warning
    (hc : ∀ r ∈ runs p, (s p).CoversConcurrent r.accesses) (xs : Set N)
    (hw : (ofRuns s runs).Holds (.disjoint p .warning xs)) :
    (ofRuns s runs).Holds (.disjoint p .mayRace xs) :=
  fun _ hx => Support.Summary.raceFree_of_no_warning hc (hw hx)

end Silmaril.Logic.WhileInstitution.Enriched
