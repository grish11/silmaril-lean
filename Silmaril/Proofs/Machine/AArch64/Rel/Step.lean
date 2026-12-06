module

public import Silmaril.Machine.AArch64.Rel.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Proofs.Machine.AArch64.Rel.Exec

/-!
# AArch64 whole step, written as rules: proofs

Proofs about `Step` for `Silmaril.Machine.AArch64.Rel.Thms`.

**Agreement with the runner**, the two halves of `Step.iff_step`:

* `step_eq_of_step`: an outcome the rules allow is the outcome of `MState.step`. By cases
  on the rule. Each of the five cases is one of the five statements of
  `Silmaril.Machine.AArch64.Step.Thms` about how a step ends; the cases `spMisaligned` and
  `executes` carry the alignment of the stack pointer from `mod 16` to bits 3:0 with
  `spAligned_iff`, and the case `executes` then uses `exec_eq_of_execRel`.
* `step_step`: the outcome of `MState.step` is allowed by a rule. By cases on the fetch,
  then on whether the PC is `lastInstrAddress`, then on `decode`, then on whether the
  instruction is a load from a misaligned stack pointer; the last case uses
  `execRel_exec`.

**The rules read backwards.** These seven are proved by cases on the rule. They use no
statement about `MState.step` or `Instr.exec`, and neither agreement theorem.

* `eq_fetchFault_of_fetch_none`, `eq_unsupported_of_decode_none`,
  `eq_unsupported_of_last_address`, `eq_unsupported_of_sp_misaligned`,
  `execRel_of_fetch_decode`: under the premises of one rule, the outcome is the one of that
  rule.
* `execRel_of_step_retired`: a step that retires executed the instruction that the fetched
  word decodes to.
* `step_dataFault_inv`: a step that ends in `dataFault` executed an LDRB whose load failed.

**One more statement about the runner.** `step_eq_dataFault_iff`: when `MState.step` gives
`dataFault`. It uses both agreement theorems.

In a case whose rule does not fit the premises, two facts contradict each other: a fetch
that both fails and gives a word, a word that both decodes and does not, a PC that both is
and is not `lastInstrAddress`, or a stack pointer that both is and is not a multiple of 16.
Where two rules fetched a word, the two words are equal because `fetch` is a function.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Rel

open Silmaril.Machine.AArch64

/-! ## Agreement with the runner -/

/-- If the rules allow the outcome `o` for a step in `m`, then `MState.step` gives `o`. -/
theorem step_eq_of_step {m : MState} {o : Outcome} (h : Step m o) : m.step = o := by
  cases h with
  | fetchFails failed => exact MState.step_fetchFault failed
  | decodeRejects fetched rejected =>
    exact MState.step_unsupported_of_decode_none fetched rejected
  | lastAddress fetched last => exact MState.step_unsupported_of_last_address fetched last
  | spMisaligned fetched decoded checks misaligned =>
    exact MState.step_unsupported_of_sp_misaligned fetched decoded checks
      fun h => misaligned ((spAligned_iff _).mp h)
  | executes fetched decoded notLast rule spAligned =>
    rw [MState.step_of_fetch_decode fetched decoded notLast
      fun h => (spAligned_iff _).mpr (spAligned h)]
    exact exec_eq_of_execRel rule

/-- The outcome of `MState.step` is allowed by a rule, for every state. -/
theorem step_step (m : MState) : Step m m.step := by
  cases fetched : fetch m.memory m.core.pc with
  | none =>
    rw [MState.step_fetchFault fetched]
    exact .fetchFails fetched
  | some word =>
    by_cases last : m.core.pc = lastInstrAddress
    · rw [MState.step_unsupported_of_last_address fetched last]
      exact .lastAddress fetched last
    · cases decoded : decode word with
      | none =>
        rw [MState.step_unsupported_of_decode_none fetched decoded]
        exact .decodeRejects fetched decoded
      | some instr =>
        by_cases bad : instr.checksSPAlignment = true ∧ m.core.sp.toNat % 16 ≠ 0
        · rw [MState.step_unsupported_of_sp_misaligned fetched decoded bad.1
            fun h => bad.2 ((spAligned_iff _).mp h)]
          exact .spMisaligned fetched decoded bad.1 bad.2
        · have spAligned : instr.checksSPAlignment = true → m.core.sp.toNat % 16 = 0 :=
            fun checks => Decidable.byContradiction fun h => bad ⟨checks, h⟩
          rw [MState.step_of_fetch_decode fetched decoded last
            fun h => (spAligned_iff _).mpr (spAligned h)]
          exact .executes fetched decoded last (execRel_exec instr m) spAligned

/-! ## The rules read backwards -/

/-- If the fetch fails, the only outcome the rules allow is `fetchFault`. -/
theorem eq_fetchFault_of_fetch_none {m : MState} {o : Outcome}
    (failed : fetch m.memory m.core.pc = none) (h : Step m o) : o = .fetchFault := by
  cases h with
  | fetchFails => rfl
  | decodeRejects fetched => exact nomatch failed.symm.trans fetched
  | lastAddress fetched => exact nomatch failed.symm.trans fetched
  | spMisaligned fetched => exact nomatch failed.symm.trans fetched
  | executes fetched => exact nomatch failed.symm.trans fetched

/-- If a word is fetched that does not decode, the only outcome the rules allow is
`unsupported` with that word. -/
theorem eq_unsupported_of_decode_none {m : MState} {o : Outcome} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (rejected : decode word = none)
    (h : Step m o) : o = .unsupported word := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | lastAddress fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | spMisaligned fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | executes fetched' decoded =>
    rw [Option.some.inj (fetched'.symm.trans fetched), rejected] at decoded
    exact nomatch decoded

/-- If a word is fetched at `lastInstrAddress`, the only outcome the rules allow is
`unsupported` with that word. -/
theorem eq_unsupported_of_last_address {m : MState} {o : Outcome} {word : BitVec 32}
    (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress)
    (h : Step m o) : o = .unsupported word := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | lastAddress fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | spMisaligned fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | executes _ _ notLast => exact absurd last notLast

/-- If a word is fetched that decodes to an instruction which calls `CheckSPAlignment()`,
and the stack pointer is not a multiple of 16, the only outcome the rules allow is
`unsupported` with that word. There is no premise about the PC: at `lastInstrAddress` the
rule `lastAddress` gives the same outcome. -/
theorem eq_unsupported_of_sp_misaligned {m : MState} {o : Outcome} {word : BitVec 32}
    {instr : Instr} (fetched : fetch m.memory m.core.pc = some word)
    (decoded : decode word = some instr) (checks : instr.checksSPAlignment = true)
    (misaligned : m.core.sp.toNat % 16 ≠ 0) (h : Step m o) : o = .unsupported word := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | lastAddress fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | spMisaligned fetched' => rw [Option.some.inj (fetched'.symm.trans fetched)]
  | executes fetched' decoded' _ _ spAligned =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    cases decoded'
    exact absurd (spAligned checks) misaligned

/-- If a word is fetched that decodes to `instr`, away from `lastInstrAddress`, and the
stack pointer is a multiple of 16 if `instr` calls `CheckSPAlignment()`, then every outcome
the rules allow for the step is one that `ExecRel` allows for `instr`. Without the last
hypothesis the statement is false: the rule `spMisaligned` gives `unsupported`, which no
rule of `ExecRel` gives. -/
theorem execRel_of_fetch_decode {m : MState} {o : Outcome} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (notLast : m.core.pc ≠ lastInstrAddress)
    (spAligned : instr.checksSPAlignment = true → m.core.sp.toNat % 16 = 0)
    (h : Step m o) : ExecRel instr m o := by
  cases h with
  | fetchFails failed => exact nomatch failed.symm.trans fetched
  | decodeRejects fetched' rejected =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at rejected
    exact nomatch rejected
  | lastAddress _ last => exact absurd last notLast
  | spMisaligned fetched' decoded' checks misaligned =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    cases decoded'
    exact absurd (spAligned checks) misaligned
  | executes fetched' decoded' _ rule =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    rw [Option.some.inj decoded']
    exact rule

/-- If a step retires and the fetched word decodes to `instr`, then `ExecRel` allows that
outcome for `instr`. The other four rules end in `fetchFault` or `unsupported`, so only
the rule `executes` can have given `retired`. That the PC is not `lastInstrAddress`, and
that the stack pointer is aligned for a load that uses it, are therefore no premises. -/
theorem execRel_of_step_retired {m next : MState} {word : BitVec 32} {instr : Instr}
    (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
    (h : Step m (.retired next)) : ExecRel instr m (.retired next) := by
  cases h with
  | executes fetched' decoded' _ rule =>
    rw [Option.some.inj (fetched'.symm.trans fetched), decoded] at decoded'
    rw [Option.some.inj decoded']
    exact rule

/-- A step that ends in `dataFault` was made by the rule `executes` on an LDRB whose load
failed: the other four rules end in `fetchFault` or `unsupported`, and the only rules of
`ExecRel` that end in `dataFault` are the three `…Fault` rules of LDRB
(`execRel_dataFault_inv`). So a word was fetched, it decoded to an LDRB, the PC was not
`lastInstrAddress`, the stack pointer was a multiple of 16 if it was the base, and the load
at the address of the form failed. -/
theorem step_dataFault_inv {m : MState} (h : Step m .dataFault) :
    ∃ word rt rn index, fetch m.memory m.core.pc = some word ∧
      decode word = some (.loadStoreImm .ldrb rt rn index) ∧ m.core.pc ≠ lastInstrAddress ∧
      (rn = 31#5 → m.core.sp.toNat % 16 = 0) ∧
      loadByte m.memory
        (match index with
          | .postIndex _ => m.core.readXSP .w64 rn
          | _ => m.core.readXSP .w64 rn + Spec.indexOffset index) = none := by
  generalize ho : Outcome.dataFault = o at h
  cases h with
  | fetchFails => cases ho
  | decodeRejects => cases ho
  | lastAddress => cases ho
  | spMisaligned => cases ho
  | executes fetched decoded notLast rule spAligned =>
    cases ho
    obtain ⟨rt, rn, index, rfl, failed⟩ := execRel_dataFault_inv rule
    exact ⟨_, rt, rn, index, fetched, decoded, notLast,
      fun h => spAligned (by simp [Instr.checksSPAlignment, h]), failed⟩

/-! ## One more statement about the runner -/

/-- `MState.step` gives `dataFault` exactly when a word is fetched, it decodes to an LDRB,
the PC is not `lastInstrAddress`, the stack pointer is a multiple of 16 if it is the base,
and the load at the address of the form fails. From left to right it is
`step_dataFault_inv` carried over by `step_step`; from right to left the rule `executes`
with the `…Fault` rule of the form, carried over by `step_eq_of_step`. -/
theorem step_eq_dataFault_iff {m : MState} :
    m.step = .dataFault ↔
      ∃ word rt rn index, fetch m.memory m.core.pc = some word ∧
        decode word = some (.loadStoreImm .ldrb rt rn index) ∧ m.core.pc ≠ lastInstrAddress ∧
        (rn = 31#5 → m.core.sp.toNat % 16 = 0) ∧
        loadByte m.memory
          (match index with
            | .postIndex _ => m.core.readXSP .w64 rn
            | _ => m.core.readXSP .w64 rn + Spec.indexOffset index) = none := by
  constructor
  · intro h
    exact step_dataFault_inv (h ▸ step_step m)
  · rintro ⟨word, rt, rn, index, fetched, decoded, notLast, spAligned, failed⟩
    refine step_eq_of_step (.executes fetched decoded notLast ?_
      fun checks => spAligned (by simpa [Instr.checksSPAlignment] using checks))
    cases index with
    | unsignedOffset imm12 => exact .ldrbOffsetFault rt rn imm12 failed
    | preIndex imm9 => exact .ldrbPreFault rt rn imm9 failed
    | postIndex imm9 => exact .ldrbPostFault rt rn imm9 failed

end Silmaril.Proofs.Machine.AArch64.Rel
