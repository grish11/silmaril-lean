module

public import Silmaril.SSA.LexicalComparison.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Sem.Thms

/-! Public clients of the comparison with Neel Krishnaswami's `notes/ssa.md` §§2.4–2.7. -/

@[expose] public section

namespace SSA.LexicalComparison.Examples

open LexEquations

variable {S : Sig} {Γ L : Ctx S}

/-- One where with two unit labels. The entry visits both, then exits. -/
def twoLabels (S : Sig) : Rgn S [] [.unit] :=
  .wh [.unit, .unit] (.br .z .unit) fun _ x => match x with
    | .z => .br (.s .z) (.var .z)
    | .s .z => .br (.s (.s .z)) (.var .z)

theorem twoLabels_paper : IsPaper (twoLabels S) :=
  ⟨trivial, fun _ x => match x with | .z => trivial | .s .z => trivial⟩

/-- A literal loop count fails for the unshared translation. -/
theorem twoLabels_depths :
    whereDepths (twoLabels S) 0 = [0] ∧
    iterDepths (twoLabels S).tr.D 0 = [0, 0] ∧
    iterDepths (lower (twoLabels S)) 0 = [0] :=
  ⟨rfl, by rfl', lower_depths _ twoLabels_paper 0⟩

end SSA.LexicalComparison.Examples
