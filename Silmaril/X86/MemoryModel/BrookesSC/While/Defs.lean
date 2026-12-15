module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Word.Defs
public import Silmaril.X86.MemoryModel.BrookesSC.Defs

/-! # Scheduled SC events as atomic Brookes WHILE effects -/

@[expose] public section

namespace Silmaril.X86.MemoryModel.BrookesSC.While

open Silmaril.Semantics.Brookes Silmaril.Logic.BrookesSC.Concrete

universe u

variable {Tid Addr Val : Type u} [DecidableEq Tid] [DecidableEq Addr]

/-- Interpret one event in the existing homogeneous, lock-free SC world.
The event fixes the load reply. A fence has the identity store transition. -/
def scLetter (e : Memory.Event Tid Addr Val) : Command (Store (world Tid Addr Val)) :=
  Semantics.Brookes.While.effect (EventTrans e)

end Silmaril.X86.MemoryModel.BrookesSC.While
