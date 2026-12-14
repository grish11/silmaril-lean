module

public import Silmaril.X86.MemoryModel.BrookesSC.While.Defs
public import Silmaril.X86.MemoryModel.BrookesSC.Thms
public import Silmaril.Semantics.Brookes.While.Word.Thms

/-!
# SC execution and closed completion for the same finite schedule

The comparison uses `execution_iff_runs` on total homogeneous heaps without
locks or external operations. The ordered event list, including thread tags
and load replies, is a parameter on both sides. A singleton observation does
not recover this list. There is no claim about which schedules a parallel
program permits, weak memory, or infinite executions.
-/

public section

namespace Silmaril.X86.MemoryModel.BrookesSC.While

open Silmaril.Semantics.Brookes

universe u

variable {Tid Addr Val : Type u} [DecidableEq Tid] [DecidableEq Addr]
variable {h h' : Addr → Val} {es : List (Memory.Event Tid Addr Val)}

/-- Both directions preserve the specified word and the two heaps. -/
theorem execution_iff_word_completes :
    Memory.Execution Memory.SC.Step h es h' ↔
      (Word.eval scLetter es).completes (storeOf h) (storeOf h') () :=
  execution_iff_runs.trans (Semantics.Brookes.While.eval_effect_completes_iff EventTrans).symm

/-- With decidable value equality, the existing SC validator decides whether
the schedule runs and computes the only possible final heap. -/
theorem run_eq_some_iff_word_completes [DecidableEq Val] :
    Memory.SC.run h es = some h' ↔
      (Word.eval scLetter es).completes (storeOf h) (storeOf h') () :=
  Memory.SC.run_eq_some_iff.trans execution_iff_word_completes

end Silmaril.X86.MemoryModel.BrookesSC.While
