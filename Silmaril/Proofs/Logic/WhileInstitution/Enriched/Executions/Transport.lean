module

public import Silmaril.Logic.WhileInstitution.Enriched.Executions.Defs
import Silmaril.Logic.WhileInstitution.Effects.Thms
import Silmaril.Logic.WhileInstitution.Enriched.Thms
import Silmaril.Logic.WhileInstitution.Support.Thms

/-! # Transport of syntax summaries and observations of admitted runs -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Enriched

open Silmaril.Logic.WhileInstitution Silmaril.Logic.WhileInstitution.Enriched

universe w o
variable {P Q : Type w} {T N R : Type} {O : Type o}

theorem ofRuns_pull (f : P → Q) (g : N → R) (hg : Function.Injective g)
    (s : P → Support.Summary N) (s' : Q → Support.Summary R)
    (runs : P → Set (Run T N O)) (runs' : Q → Set (Run T R O))
    (hs : ∀ p, s' (f p) = (s p).map g)
    (hr : ∀ p, runs' (f p) = Run.rename g '' runs p) :
    (ofRuns s' runs').pull f g = ofRuns s runs := by
  apply pull_eq
  · intro p
    ext o
    simp only [ofRuns, Set.mem_ofPred_eq, hr, Set.exists_mem_image, Run.rename]
  · intro p k x
    cases k with
    | occurs | warning | syntactic =>
      simp only [ofRuns, Set.mem_ofPred_eq, hs, Support.Summary.mem_support_map_iff g hg,
        Support.Summary.mem_accesses_map_iff g hg, Support.Summary.warns_map_iff g hg]
    | may | must | mayRace =>
      simp only [ofRuns, Effects.May, Effects.Must, Effects.MayRace, Set.mem_ofPred_eq,
        hr, Set.exists_mem_image, Set.forall_mem_image, Run.rename,
        Effects.Execution.accesses_rename_iff _ hg, Effects.Execution.race_rename_iff _ hg]

end Silmaril.Proofs.Logic.WhileInstitution.Enriched
