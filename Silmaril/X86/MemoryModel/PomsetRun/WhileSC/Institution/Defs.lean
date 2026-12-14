module

public import Silmaril.Logic.WhileInstitution.Signatures.Defs
public import Silmaril.Machine.PomsetRun.While.Defs
public import Silmaril.Semantics.SparcTso.WhilePO.Shared.Defs
public import Silmaril.X86.MemoryModel.PomsetRun.Defs

/-!
# Finite SC observations of assignment-only WHILE

The program orders come from Kavanagh and Brookes,
[A Denotational Semantics for SPARC TSO](https://arxiv.org/abs/1711.00931v4),
§§3.1–3.2, before quotienting. We run them with the library's SC machine
on total heaps. The event list retains thread identifiers (unconstrained
by the order labels) and a fence for every matched skip, including literals.
This observation excludes buffered execution and infinite schedules.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution

open Silmaril.Semantics.While (Program PProgram)
open Silmaril.Semantics.While.SparcTso (toAtom toBExp)
open Silmaril.Semantics.SparcTso (BExp Cmd TPomset)
open Silmaril.Semantics.SparcTso.WhilePO (program)
open Silmaril.Machine.PomsetRun.While (Finishes)
open Silmaril.Memory (Event)

universe u

/-- Initial heap, complete event word, final heap. -/
abbrev Observation (T X V : Type u) := (X → V) × List (Event T X V) × (X → V)

variable (T : Type u) {X V : Type u} [DecidableEq X]

def observe (C : Set (TPomset X V)) : Set (Observation T X V) :=
  {o | Finishes scProgram C o.1 o.2.1 o.2.2}

def seqModel : Program X V Empty → Set (Observation T X V) :=
  observe T ∘ Semantics.Pomset.While.Shared.sequential Cmd.skip.ppo
    (program ∘ toAtom) (BExp.ppoAt ∘ toBExp)

def parModel : PProgram X V Empty → Set (Observation T X V) :=
  observe T ∘ Semantics.SparcTso.WhilePO.Shared.program

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution
