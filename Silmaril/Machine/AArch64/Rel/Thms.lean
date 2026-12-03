module

public import Silmaril.Machine.AArch64.Rel.Defs
import Silmaril.Proofs.Machine.AArch64.Rel.Exec

/-!
# AArch64 execute, written as rules: agreement with the runner

Statements about `ExecRel` of `Silmaril.Machine.AArch64.Rel.Defs`, the rules for one
decoded instruction, and `Instr.exec` of `Silmaril.Machine.AArch64.Step.Defs`, the runner.
Worked examples are in `Silmaril.Machine.AArch64.Rel.Examples.Thms`.

* `ExecRel.exec_eq`: an outcome the rules allow is the outcome of the runner.
* `ExecRel.of_exec`: the outcome of the runner is allowed by the rules.
* `ExecRel.iff_exec`: the two together. `ExecRel instr m o` holds exactly when
  `instr.exec m = o`.
* `ExecRel.unique`: the rules allow at most one outcome for an instruction in a state.
* `ExecRel.ret_inv`, `ExecRel.add_inv`, `ExecRel.adds_inv`, `ExecRel.sub_inv`,
  `ExecRel.subs_inv`, `ExecRel.csel_inv`, `ExecRel.csinv_inv`: each kind of instruction
  read backwards. If the rules allow an outcome, it is the outcome of the rule for that
  instruction; for a select, of one of its two rules, with that rule's premise. They are
  proved from the rules alone, by cases, without the runner.

## What agreement shows

The rules use `Spec.addWithCarry` and `Spec.condHolds`; the runner uses `addWithCarry` and
`condHolds`. The proof adds no new arithmetic evidence beyond `addWithCarry_eq_spec_of_pos`
and `condHolds_eq_spec` of `Silmaril.Machine.AArch64.Flags.Thms`. It shows that the rules
and the runner put the pieces together in the same way: which registers are read, whether
the second operand is inverted, what the carry-in is, whether the flags are written, which
branch a select takes, and what the PC becomes.

## What agreement does not show

* **The decoder.** Both sides take a decoded `Instr`. Whether a word decodes to the right
  `Instr` is no part of it.
* **Anything about hardware.** Both sides are written by hand from the Arm text.
* **The shared pieces.** `State.readX`, `State.writeX`, `State.setPC`, `State.setNZCV` and
  `shiftReg` have no second version. The rules and the runner use the same five functions,
  so a mistake in one of them would be in both.
* **A mistake made the same way twice.** The rules and the runner were written from the
  same Arm lines and have the same shape, so the proof is a rewrite. A reading mistake
  that is in both would pass (module documentation of `…Rel.Defs`).
* **A whole step.** The statements are about `Instr.exec`, at every PC. Fetch, decode and
  the guard at `lastInstrAddress` belong to `MState.step` and are no part of them.

The longer proofs are in `Silmaril.Proofs.Machine.AArch64.Rel.Exec`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- If the rules allow the outcome `o` for `instr` in the state `m`, the runner gives `o`. -/
theorem ExecRel.exec_eq {instr : Instr} {m : MState} {o : Outcome} (h : ExecRel instr m o) :
    instr.exec m = o :=
  Silmaril.Proofs.Machine.AArch64.Rel.exec_eq_of_execRel h

/-- The rules allow the outcome of the runner, for every instruction and every state. So
the rules allow at least one outcome everywhere. -/
theorem ExecRel.of_exec (instr : Instr) (m : MState) : ExecRel instr m (instr.exec m) :=
  Silmaril.Proofs.Machine.AArch64.Rel.execRel_exec instr m

/-- The rules and the runner agree: the rules allow the outcome `o` for `instr` in the
state `m` exactly when the runner gives `o`. This does not cover the decoder, and it says
nothing about hardware (module documentation). -/
theorem ExecRel.iff_exec {instr : Instr} {m : MState} {o : Outcome} :
    ExecRel instr m o ↔ instr.exec m = o :=
  ⟨ExecRel.exec_eq, fun h => h ▸ ExecRel.of_exec instr m⟩

/-- The rules allow at most one outcome for an instruction in a state. -/
theorem ExecRel.unique {instr : Instr} {m : MState} {o₁ o₂ : Outcome}
    (h₁ : ExecRel instr m o₁) (h₂ : ExecRel instr m o₂) : o₁ = o₂ :=
  h₁.exec_eq.symm.trans h₂.exec_eq

/-! ## The rules read backwards

Proved from the rules, by cases; `Instr.exec` is not used. -/

section Inversion

variable {m : MState} {o : Outcome} {w : Width} {rd rn rm : Reg} {shift : ShiftType}
  {amount : BitVec 6} {cond : BitVec 4}

/-- RET: the only outcome the rules allow is the one of the rule `ret`. -/
theorem ExecRel.ret_inv (h : ExecRel (.ret rn) m o) :
    o = .retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩ := by
  cases h; rfl

/-- ADD: the only outcome the rules allow is the one of the rule `add`. -/
theorem ExecRel.add_inv (h : ExecRel (.addSubShifted w .add false rd rn rm shift amount) m o) :
    o = .retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
      (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- ADDS: the only outcome the rules allow is the one of the rule `adds`. -/
theorem ExecRel.adds_inv (h : ExecRel (.addSubShifted w .add true rd rn rm shift amount) m o) :
    o = .retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
      (Spec.addWithCarry (m.core.readX w rn)
        (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- SUB: the only outcome the rules allow is the one of the rule `sub`. -/
theorem ExecRel.sub_inv (h : ExecRel (.addSubShifted w .sub false rd rn rm shift amount) m o) :
    o = .retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
      (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- SUBS: the only outcome the rules allow is the one of the rule `subs`. -/
theorem ExecRel.subs_inv (h : ExecRel (.addSubShifted w .sub true rd rn rm shift amount) m o) :
    o = .retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
      (Spec.addWithCarry (m.core.readX w rn)
        (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩ := by
  cases h; rfl

/-- CSEL: either the condition holds and the outcome is that of `cselHolds`, or it does not
hold and the outcome is that of `cselElse`. -/
theorem ExecRel.csel_inv (h : ExecRel (.condSelect w .csel rd rn rm cond) m o) :
    (Spec.condHolds cond m.core.nzcv = true ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩) ∨
      (Spec.condHolds cond m.core.nzcv = false ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | cselHolds _ _ _ _ holds => exact .inl ⟨holds, rfl⟩
  | cselElse _ _ _ _ fails => exact .inr ⟨fails, rfl⟩

/-- CSINV: either the condition holds and the outcome is that of `csinvHolds`, or it does
not hold and the outcome is that of `csinvElse`. -/
theorem ExecRel.csinv_inv (h : ExecRel (.condSelect w .csinv rd rn rm cond) m o) :
    (Spec.condHolds cond m.core.nzcv = true ∧ o =
        .retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩) ∨
      (Spec.condHolds cond m.core.nzcv = false ∧ o = .retired
        ⟨(m.core.writeX w rd (~~~(m.core.readX w rm))).setPC (m.core.pc + 4), m.memory⟩) := by
  cases h with
  | csinvHolds _ _ _ _ holds => exact .inl ⟨holds, rfl⟩
  | csinvElse _ _ _ _ fails => exact .inr ⟨fails, rfl⟩

end Inversion

end Silmaril.Machine.AArch64
