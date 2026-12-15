module

public import Silmaril.Semantics.BrookesRA.Memory.Thms

/-! Byte-valued instances for the §7.2 infimum tests. The general predicate
`infAt` is defined in `Memory.Defs`. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA

namespace Example73

/-- Locations x and y are represented by false and true, respectively. -/
def xy (x y : ℚ) : View Bool := fun l => if l then y else x

def x0 : Message Bool UInt8 := ⟨false, 0, -1, xy 0 0⟩
def x5 : Message Bool UInt8 := ⟨false, 2,  4, xy 5 7⟩
def x7 : Message Bool UInt8 := ⟨false, 4,  5, xy 7 0⟩
def y0 : Message Bool UInt8 := ⟨true,  1, -1, xy 0 0⟩
def y5 : Message Bool UInt8 := ⟨true,  3,  0, xy 7 5⟩
def y7 : Message Bool UInt8 := ⟨true,  5,  6, xy 0 7⟩

/-- Example 6.6, used unchanged in Example 7.3 of
[Dvir, Kammar and Lahav](https://doi.org/10.1145/3715096). -/
noncomputable def memory : Memory Bool UInt8 := by
  classical exact {x0, x5, x7, y0, y5, y7}

end Example73

namespace SingleLocation

def early : Message Unit UInt8 := ⟨(), 0, -1, fun _ => 0⟩
def late : Message Unit UInt8 := ⟨(), 1, 0, fun _ => 1⟩

def original : Memory Unit UInt8 := {late}

noncomputable def extended : Memory Unit UInt8 := by
  classical exact {early, late}

end SingleLocation

end Silmaril.Semantics.BrookesRA
