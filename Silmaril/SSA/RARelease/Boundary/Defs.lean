module

public import Silmaril.SSA.RARelease.Traces.Thms
public import Silmaril.SSA.RADKL.Boundary.Thms

/-! Tests for the scope of the clock quantifier and the effect of publishing a view. -/

@[expose] public section

namespace SSA.RARelease.Boundary

open RADKL

/-- Compact encoding of the endpoints 0 and 2 in the two-message test. -/
def dense : Tick 1 := fun _ t => if t = 0 then 0 else 1

/-- Both write false. To match the return of straight, inspect must read true. -/
def straight : Program 1 Bool Bool := .ret ⟨[(0, false)], true⟩

def inspect : Program 1 Bool Bool := .ask 0 fun x => .ret ⟨[(0, false)], x⟩

/-- A well-formed history of two locations with a later write at key 0. -/
def base (i : Fin 2) : Msg 2 Bool := ⟨i, false, -1, fun _ => 0⟩

def high : Msg 2 Bool := ⟨0, true, 0, fun i => if i = 0 then 1 else 0⟩

noncomputable def heap : Mem 2 Bool :=
  letI := Classical.decEq (Msg 2 Bool)
  {base 0, base 1, high}

/-- The second release overwrites the coordinate advanced by the unused
read. The first release has already published it at another location. -/
def send : Program 2 Bool Bool := .ret ⟨[(1, true), (0, true)], true⟩

def acquireSend : Program 2 Bool Bool := .ask 0 (fun _ => send)

end SSA.RARelease.Boundary
