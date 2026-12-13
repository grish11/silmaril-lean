module

public import Silmaril.Semantics.PwT.DraftFragment.Defs
public import Silmaril.Semantics.PwT.DraftInit.Defs

/-!
# Observations of the finite draft READ/READ/literal-store fragment

The Leaky Semicolon, Defs. 4.4 and 9.4, Fig. 1 and §4.7 at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT
namespace DraftRead

/-- Either bracketing of the same three named operands. -/
def Bracketed (seq : Model → Model → Model → Prop) (P A B C : Model) : Prop :=
  (∃ AB, seq AB A B ∧ seq P AB C) ∨ (∃ BC, seq BC B C ∧ seq P A BC)

/-- Two matching singleton literal stores around an already composed
suffix, x := i followed by y := j. S1, S2 and S6 still apply. -/
def Prefix (a : DraftRead) (α : ThreadId) (x y : Loc) (i j : Value) (T P : Model) : Prop :=
  i ∈ a.values ∧ j ∈ a.values ∧ ∃ h k M,
    a.SeqOn T (({ a with x := x } : DraftRead).initWrite α h i) M ∧
    a.SeqOn M (({ a with x := y } : DraftRead).initWrite α k j) P

end DraftRead
end Silmaril.Semantics.PwT
