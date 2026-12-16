module

public import Silmaril.SSA.RARelease.Sequence.Thms
public import Silmaril.SSA.RADKL.Boundary.Thms

/-! The source's write-read elimination law and its reverse. -/

@[expose] public section

namespace SSA.RARelease.Sequence

variable {n : ℕ} {V : Type}

/-- Write and substitute the written value for the read. -/
def forward (i : Fin n) (v : V) : Prog n V V := .put i v (.ret v)

/-- Write then immediately acquire at the same location. -/
def readback (i : Fin n) (v : V) : Prog n V V := .put i v (.get i .ret)

namespace Boundary

open RADKL

/-- Occupies the vacant segment between the messages of `pair 1`. -/
def middle : Msg 1 Bool := ⟨0, false, 0, fun _ => 1⟩

noncomputable def filled : Mem 1 Bool := extend (RADKL.Boundary.pair 1) middle

end Boundary
end SSA.RARelease.Sequence
