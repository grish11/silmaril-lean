module

public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution.Defs
public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared.Thms
public import Silmaril.Logic.WhileInstitution.Programs.Thms
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Institution.Projection

/-! # SC comparison at one WHILE signature -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution

open CategoryTheory
open Silmaril.Logic.WhileInstitution Silmaril.Logic.WhileInstitution.Signatures
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Semantics.While (Program PProgram)
open Silmaril.Semantics.While.Syntax (Cmd)
open Silmaril.Semantics.While.SparcTso (toCmd)
open Silmaril.Memory (Event Execution)
open SparcTsoSC (scTraces scRuns)

universe u v w

variable (T : Type u) {X V : Type u} [DecidableEq X]

/-- The word linearizes a program order and executes between the specified heaps. -/
theorem mem_parModel_iff (p : PProgram X V Empty) (s t : X → V) (es : List (Event T X V)) :
    (s, es, t) ∈ parModel T p ↔
      es ∈ scTraces (toCmd p).ppo ∧ Execution Silmaril.Memory.SC.Step s es t :=
  Shared.finishes_iff

/-- Fix the initial heap and forget only the final heap to obtain the existing trace set. -/
theorem project_iff (p : PProgram X V Empty) (s : X → V) (es : List (Event T X V)) :
    (∃ t, (s, es, t) ∈ parModel T p) ↔ es ∈ scRuns (toCmd p) s :=
  Shared.finishes_iff_scRuns

/-- Once the target admits the word, the source execution witnesses the same final heap. -/
theorem holds_le_iff (p q : PProgram X V Empty) :
    Sentence.Holds (parModel T) (.le p q) ↔
      ∀ s, scRuns (Tid := T) (toCmd p) s ⊆ scRuns (toCmd q) s :=
  Proofs.X86.MemoryModel.PomsetRun.WhileSC.Institution.le_iff T p q

theorem holds_eq_iff (p q : PProgram X V Empty) :
    Sentence.Holds (parModel T) (.eq p q) ↔
      ∀ s, scRuns (Tid := T) (toCmd p) s = scRuns (toCmd q) s := by
  rw [eq_iff_mutual_le, holds_le_iff, holds_le_iff, ← forall_and]
  exact forall_congr' fun _ => le_antisymm_iff.symm

theorem parModel_toPar (p : Program X V Empty) : parModel T p.toPar = seqModel T p :=
  congrArg (observe T) (Semantics.Pomset.While.Shared.parallel_toPar _ _ _ p)

variable {Sign : Type v} [Category.{w} Sign] (I : Sign ⥤ Type u) (S : Sign) [DecidableEq (I.obj S)]

/-- Restrict at the same signature, using assignment leaves and no extensions. -/
theorem reduct :
    (includeSeqComorphism (atoms I V (fixed Sign Empty)) (guards I V)
      (Observation T (I.obj S) V)).mod S (parModel T (X := I.obj S)) = seqModel T :=
  funext (parModel_toPar T)

theorem sat_toPar (φ : Sentence (Program (I.obj S) V Empty)) :
    (parInst (atoms I V (fixed Sign Empty)) (guards I V) (Observation T (I.obj S) V)).Sat
        (S := S) (parModel T) (φ.map Cmd.toPar) ↔
      (seqInst (atoms I V (fixed Sign Empty)) (guards I V) (Observation T (I.obj S) V)).Sat
        (S := S) (seqModel T) φ :=
  holds_map_of_agreement Cmd.toPar _ _ (parModel_toPar T) φ

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution
