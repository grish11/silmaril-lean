module

public import Silmaril.SSA.LexicalComparison.Thms
public import Silmaril.SSA.NativeEquations.Entry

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

/-- Pure record combinators need pure inputs. In particular, projecting
a local block from a recursive record need not be syntactically pure. -/
theorem projection_not_pure {A : S.Ty} (W : Blocks S Γ [] [A]) :
    ¬ (LTm.proj .z (LTm.whFix (K := []) [A] fun _ x => (W x).tr)).Pure := by
  intro h
  cases h with | snd hf => cases hf

/-- A nested entry skips an inner block. The block mentions the first
free label. Avoidance of that label must still fail. -/
def hiddenJump (S : Sig) : Rgn S [] [.unit, .unit] :=
  .wh [.unit] (.br (.s (.s .z)) .unit) (Rgn.Blocks.one (.br (.s .z) (.var .z)))

theorem hiddenJump_rejected : ¬ Targets (hiddenJump S) (Ren.appR [.unit] (K := [.unit])) := by
  intro h
  obtain ⟨x, e⟩ := h.2 .z
  cases x <;> cases e

/-- (E3) into structured iteration code. No reflection premise. -/
example {r s : Rgn S Γ L} (h : RegionEq r s) : Eqv (lower r) (lower s) :=
  inherited_iff_lower.mp h.sound

/-- This witness against native LambdaSSA's historical relation satisfies
the independent lexical relation, so it does not refute §5 point 3. -/
theorem entry_paper : RegionEq NativeEquations.Entry.flat NativeEquations.Entry.moved :=
  paper_wh_let _ _ _ ⟨⟨⟨(by intro h; cases h), trivial⟩, trivial⟩,
    fun _ x => match x with | .z => trivial | .s .z => trivial⟩

end SSA.LexicalComparison.Examples
