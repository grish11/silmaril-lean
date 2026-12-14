module

public import Silmaril.Logic.WhileInstitution.Pomsets.Fold.Defs
public import Silmaril.Logic.WhileInstitution.Pomsets.Thms
public import Silmaril.Logic.WhileInstitution.Programs.Thms
public import Silmaril.Semantics.Pomset.While.Shared.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Fold.Parallel

/-! # Restricting and comparing concrete WHILE pomset models -/

public section

namespace Silmaril.Logic.WhileInstitution.Pomsets

open Semantics CategoryTheory
open While.Syntax (Cmd PCmd)
open Pomset.While.Shared (sequential parallel parallel_toPar sequential_map parallel_map)
open Institution.Observational (Sentence)

universe e

section Comparisons

variable {A G L : Type*} (skip : Set (Pomset.{e} L))
  (atom : A → Set (Pomset.{e} L)) (guard : G → Bool → Set (Pomset.{e} L))

/-- Sequential inclusion preserves and reflects comparisons of concrete outcomes. -/
theorem holds_raw_toPar (φ : Sentence (Cmd A G)) :
    Sentence.Holds (parallel skip atom guard) (φ.map Cmd.toPar) ↔
      Sentence.Holds (sequential skip atom guard) φ :=
  holds_map_of_agreement Cmd.toPar _ _ (parallel_toPar skip atom guard) φ

/-- The same inclusion is exact when both models observe up to isomorphism. -/
theorem holds_toPar (φ : Sentence (Cmd A G)) :
    Sentence.Holds (parModel skip atom guard) (φ.map Cmd.toPar) ↔
      Sentence.Holds (seqModel skip atom guard) φ :=
  holds_map_of_agreement Cmd.toPar _ _
    (fun p => congrArg (fun D => (Pomset.generate D).val) (parallel_toPar skip atom guard p)) φ

/-- The two orientations of a fork have identical observations. -/
theorem par_comm (p q : PCmd A G) :
    Sentence.Holds (parModel skip atom guard) (.eq (.par p q) (.par q p)) :=
  Proofs.Logic.WhileInstitution.Pomsets.par_comm skip atom guard p q

end Comparisons

section Signatures

universe u v a g

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)
  {S T : Sign} {L : Type*} (skip : Set (Pomset.{e} L))
  (atom : A.obj T → Set (Pomset.{e} L)) (guard : G.obj T → Bool → Set (Pomset.{e} L))

/-- The inclusion comorphism restricts this parallel model to the sequential one. -/
theorem includeSeq_mod :
    (includeSeqComorphism A G (Pomset.{e} L)).mod T (parModel skip atom guard) =
      seqModel skip atom guard :=
  funext fun p => congrArg (fun D => (Pomset.generate D).val)
    (parallel_toPar skip atom guard p)

/-- Reduct along a signature arrow precomposes the two leaf handlers. -/
theorem seqModel_reduct (σ : S ⟶ T) :
    (seqInst A G (Pomset.{e} L)).reduct σ (seqModel skip atom guard) =
      seqModel skip (atom ∘ A.map σ) (guard ∘ G.map σ) :=
  funext fun p => congrArg (fun D => (Pomset.generate D).val)
    (sequential_map skip atom guard (A.map σ) (G.map σ) p)

/-- Parallel model reduct uses the same leaf precomposition, including under forks. -/
theorem parModel_reduct (σ : S ⟶ T) :
    (parInst A G (Pomset.{e} L)).reduct σ (parModel skip atom guard) =
      parModel skip (atom ∘ A.map σ) (guard ∘ G.map σ) :=
  funext fun p => congrArg (fun D => (Pomset.generate D).val)
    (parallel_map skip atom guard (A.map σ) (G.map σ) p)

/-- Include the programs and injectively relabel the parallel fold's outcomes.
The comparison in this target model holds exactly when the source one does. -/
theorem sat_includeSeq_relabel_iff {K : Type*} (f : L → K) (hf : Function.Injective f)
    (φ : Sentence (Cmd (A.obj T) (G.obj T))) :
    (parInst A G (Pomset.{e} K)).Sat (S := T)
      (observe (relabel f (parallel skip atom guard))) (φ.map Cmd.toPar) ↔
      (seqInst A G (Pomset.{e} L)).Sat (S := T) (seqModel skip atom guard) φ :=
  (holds_relabel_iff f hf (parallel skip atom guard) (φ.map Cmd.toPar)).trans
    (holds_toPar skip atom guard φ)

end Signatures

end Silmaril.Logic.WhileInstitution.Pomsets
