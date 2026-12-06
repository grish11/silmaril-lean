module

public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.State.Thms
public import Silmaril.Machine.AArch64.Step.Thms

/-!
# AArch64 execute, written as rules: proofs of agreement with the runner

The two halves of `ExecRel.iff_exec` for `Silmaril.Machine.AArch64.Rel.Thms`, and two
longer proofs from the rules alone.

* `exec_eq_of_execRel`: an outcome the rules allow is the outcome of `Instr.exec`. By cases
  on the rule. An add or subtract rule is one rewrite with the equation for `Instr.exec`
  and `addWithCarry_eq_spec_of_pos`; a select rule is `condHolds_eq_spec` and the premise
  of the rule; a B.cond rule is the same, and the rule for a taken branch also needs
  `branchOffset_eq_spec`; the ORR rule and the NOP rule are the equation for `Instr.exec`
  itself. A CBZ or CBNZ rule is its premise, carried from the number to the bits by
  `isZero_iff`, and `branchOffset_eq_spec` where the branch is taken. The MOVZ rule is
  `moveWideValue_eq_spec`. An LDRB rule is its premise about the load, given to the
  conditional equation for `Instr.exec` (`Instr.exec_ldrb_offset_of_load`,
  `…_of_fault` and the four others), with the two bridges for LDRB: the offset
  (`BitVec.ofNat_toNat` for `imm12`; for `imm9` the two forms are equal by definition) and
  the extended byte (`zeroExtend_byte_eq`).
* `execRel_exec`: the outcome of `Instr.exec` is allowed by a rule. By cases on the
  instruction, then on `op` and `setFlags`, on the value of the condition, on whether the
  register is zero, or on the form of the load and on whether the load succeeds.
* `execRel_dataFault_inv`, `execRel_ldrb_high`: two facts for
  `Silmaril.Machine.AArch64.Rel.Thms` that are proved from the rules, by cases, and use
  neither `Instr.exec` nor the two theorems above.

No arithmetic is proved here. The flag formulas and the condition table are compared in
`Silmaril.Machine.AArch64.Flags.Thms`, and the two forms of the branch offset, of the MOVZ
value, of the LDRB offsets and of the zero test in `Silmaril.Machine.AArch64.Step.Thms`.
`addWithCarry_eq_spec_of_pos` needs a width greater than zero; both data sizes, 32 and 64
bits, are.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Rel

open Silmaril.Machine.AArch64

/-- If the rules allow the outcome `o` for `instr` in `m`, then `Instr.exec` gives `o`. -/
theorem exec_eq_of_execRel {instr : Instr} {m : MState} {o : Outcome}
    (h : ExecRel instr m o) : instr.exec m = o := by
  cases h with
  | ret => rfl
  | add m w =>
    rw [Instr.exec_add, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | adds m w =>
    rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | sub m w =>
    rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | subs m w =>
    rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos (by cases w <;> decide : 0 < w.bits)]
  | cselHolds _ _ _ _ holds => rw [Instr.exec_csel, condHolds_eq_spec, holds]; rfl
  | cselElse _ _ _ _ fails => rw [Instr.exec_csel, condHolds_eq_spec, fails]; rfl
  | csinvHolds _ _ _ _ holds => rw [Instr.exec_csinv, condHolds_eq_spec, holds]; rfl
  | csinvElse _ _ _ _ fails => rw [Instr.exec_csinv, condHolds_eq_spec, fails]; rfl
  | orr => rfl
  | bCondTaken _ holds =>
    rw [Instr.exec_bCond, condHolds_eq_spec, holds, branchOffset_eq_spec]; rfl
  | bCondNotTaken _ fails => rw [Instr.exec_bCond, condHolds_eq_spec, fails]; rfl
  | cbzTaken w rt imm19 zero =>
    rw [Instr.exec_cbz, ite_eq_left ((isZero_iff _).mpr zero), branchOffset_eq_spec]
  | cbzNotTaken w rt imm19 nonzero =>
    rw [Instr.exec_cbz, ite_eq_right (fun h => nonzero ((isZero_iff _).mp h))]
  | cbnzTaken w rt imm19 nonzero =>
    have h : (m.core.readX w rt == 0#w.bits) = false :=
      Bool.eq_false_iff.mpr fun h => nonzero ((isZero_iff _).mp h)
    rw [Instr.exec_cbnz, h, branchOffset_eq_spec]
    rfl
  | cbnzNotTaken w rt imm19 zero =>
    rw [Instr.exec_cbnz, (isZero_iff _).mpr zero]
    rfl
  | movz m w rd imm16 hw => rw [Instr.exec_movz, moveWideValue_eq_spec]
  | nop => rfl
  | ldrbOffset rt rn imm12 loaded =>
    rw [BitVec.ofNat_toNat] at loaded
    rw [Instr.exec_ldrb_offset_of_load m loaded, zeroExtend_byte_eq]
  | ldrbOffsetFault rt rn imm12 failed =>
    rw [BitVec.ofNat_toNat] at failed
    exact Instr.exec_ldrb_offset_of_fault m failed
  | ldrbPre rt rn imm9 loaded =>
    rw [Instr.exec_ldrb_pre_of_load m loaded, zeroExtend_byte_eq]; rfl
  | ldrbPreFault rt rn imm9 failed => exact Instr.exec_ldrb_pre_of_fault m failed
  | ldrbPost rt rn imm9 loaded =>
    rw [Instr.exec_ldrb_post_of_load m loaded, zeroExtend_byte_eq]; rfl
  | ldrbPostFault rt rn imm9 failed => exact Instr.exec_ldrb_post_of_fault m failed

/-- The outcome of `Instr.exec` is allowed by a rule, for every instruction and state. -/
theorem execRel_exec (instr : Instr) (m : MState) : ExecRel instr m (instr.exec m) := by
  cases instr with
  | addSubShifted w op setFlags rd rn rm shift amount =>
    have pos : 0 < w.bits := by cases w <;> decide
    cases op <;> cases setFlags
    · rw [Instr.exec_add, addWithCarry_eq_spec_of_pos pos]
      exact .add m w rd rn rm shift amount
    · rw [Instr.exec_adds, addWithCarry_eq_spec_of_pos pos]
      exact .adds m w rd rn rm shift amount
    · rw [Instr.exec_sub, addWithCarry_eq_spec_of_pos pos]
      exact .sub m w rd rn rm shift amount
    · rw [Instr.exec_subs, addWithCarry_eq_spec_of_pos pos]
      exact .subs m w rd rn rm shift amount
  | condSelect w op rd rn rm cond =>
    cases h : Spec.condHolds cond m.core.nzcv <;> cases op
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselElse w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvElse w rd rn rm h
    · rw [Instr.exec_csel, condHolds_eq_spec, h]
      exact .cselHolds w rd rn rm h
    · rw [Instr.exec_csinv, condHolds_eq_spec, h]
      exact .csinvHolds w rd rn rm h
  | logicalShifted w op rd rn rm shift amount =>
    cases op
    exact .orr m w rd rn rm shift amount
  | bCond cond imm19 =>
    cases h : Spec.condHolds cond m.core.nzcv
    · rw [Instr.exec_bCond, condHolds_eq_spec, h]
      exact .bCondNotTaken imm19 h
    · rw [Instr.exec_bCond, condHolds_eq_spec, h, branchOffset_eq_spec]
      exact .bCondTaken imm19 h
  | ret rn => exact .ret m rn
  | compareBranch w op rt imm19 =>
    by_cases zero : (m.core.readX w rt).toNat = 0 <;> cases op
    · rw [Instr.exec_cbz, ite_eq_left ((isZero_iff _).mpr zero), branchOffset_eq_spec]
      exact .cbzTaken w rt imm19 zero
    · rw [Instr.exec_cbnz, (isZero_iff _).mpr zero]
      exact .cbnzNotTaken w rt imm19 zero
    · rw [Instr.exec_cbz, ite_eq_right (fun h => zero ((isZero_iff _).mp h))]
      exact .cbzNotTaken w rt imm19 zero
    · rw [Instr.exec_cbnz,
        Bool.eq_false_iff.mpr fun h => zero ((isZero_iff _).mp h), branchOffset_eq_spec]
      exact .cbnzTaken w rt imm19 zero
  | moveWide w op rd imm16 hw =>
    cases op
    rw [Instr.exec_movz, moveWideValue_eq_spec]
    exact .movz m w rd imm16 hw
  | nop => exact .nop m
  | loadStoreImm op rt rn index =>
    cases op
    cases index with
    | unsignedOffset imm12 =>
      cases loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm12.setWidth 64) with
      | none =>
        rw [Instr.exec_ldrb_offset_of_fault m loaded]
        exact .ldrbOffsetFault rt rn imm12 (by rw [BitVec.ofNat_toNat]; exact loaded)
      | some byte =>
        rw [Instr.exec_ldrb_offset_of_load m loaded, zeroExtend_byte_eq]
        exact .ldrbOffset rt rn imm12 (by rw [BitVec.ofNat_toNat]; exact loaded)
    | preIndex imm9 =>
      cases loaded : loadByte m.memory (m.core.readXSP .w64 rn + imm9.signExtend 64) with
      | none =>
        rw [Instr.exec_ldrb_pre_of_fault m loaded]
        exact .ldrbPreFault rt rn imm9 loaded
      | some byte =>
        rw [Instr.exec_ldrb_pre_of_load m loaded, zeroExtend_byte_eq]
        exact .ldrbPre rt rn imm9 loaded
    | postIndex imm9 =>
      cases loaded : loadByte m.memory (m.core.readXSP .w64 rn) with
      | none =>
        rw [Instr.exec_ldrb_post_of_fault m loaded]
        exact .ldrbPostFault rt rn imm9 loaded
      | some byte =>
        rw [Instr.exec_ldrb_post_of_load m loaded, zeroExtend_byte_eq]
        exact .ldrbPost rt rn imm9 loaded

/-! ## From the rules alone -/

/-- `dataFault` comes only from an LDRB whose load fails: the three rules that end in
`dataFault` are the `…Fault` rules of LDRB, and the premise of each is that the load at the
address of its form fails. -/
theorem execRel_dataFault_inv {instr : Instr} {m : MState} (h : ExecRel instr m .dataFault) :
    ∃ rt rn index, instr = .loadStoreImm .ldrb rt rn index ∧
      loadByte m.memory
        (match index with
          | .postIndex _ => m.core.readXSP .w64 rn
          | _ => m.core.readXSP .w64 rn + Spec.indexOffset index) = none := by
  generalize ho : Outcome.dataFault = o at h
  cases h <;> cases ho
  all_goals (rename_i failed; exact ⟨_, _, _, rfl, failed⟩)

/-- After an LDRB whose target is not its base, bits 63:8 of the target register are zero.
The byte, as a 32-bit number below 256, is written with a 32-bit write, which clears bits
63:32; the writeback does not touch a register other than the base. With register 31 as
the target nothing is written, and the read of register 31 is zero. -/
theorem execRel_ldrb_high {m next : MState} {rt rn : Reg} {index : IndexMode}
    (distinct : rt ≠ rn) (h : ExecRel (.loadStoreImm .ldrb rt rn index) m (.retired next)) :
    (next.core.readX .w64 rt).extractLsb' 8 56 = 0#56 := by
  have key : ∀ (s : State) (byte : BitVec 8),
      ((s.writeX .w32 rt (BitVec.ofNat 32 byte.toNat)).readX .w64 rt).extractLsb' 8 56 =
        0#56 := by
    intro s byte
    by_cases h31 : rt = 31#5
    · subst h31; simp
    · rw [State.readX_writeX_w32 s h31]
      revert byte
      decide
  generalize ho : Outcome.retired next = o at h
  cases h <;> cases ho
  · simpa using key _ _
  · simpa [State.readX_writeXSP_other _ distinct] using key _ _
  · simpa [State.readX_writeXSP_other _ distinct] using key _ _

end Silmaril.Proofs.Machine.AArch64.Rel
