module

import Silmaril.Machine.ArchFragment.X86.Fxch.Thms

/-! # FXCH at the end of an executable region -/

namespace Silmaril.Machine.ArchFragment.X86.Fxch

open Silmaril.Process (Memory)
open Silmaril.X86.Features
open Silmaril.X86.Features.FeatureSet (baseline64)

private def code (b : BitVec 8) : Memory :=
  ⟨[⟨0x1000, 2, ⟨true, false, true⟩⟩], Memory.install ∅ 0x1000 [0xD9, b]⟩

private def initial (b : BitVec 8) (x : X87) : MState :=
  let core : Silmaril.X86.State :=
    { regs := fun _ => 0, rip := 0x1000, flags := ⟨none, none, none, none, none, none⟩ }
  ⟨(State.ofCore core).setX87 x, code b⟩

private theorem fetched (b : BitVec 8) (x : X87) :
    (initial b x).memory.fetchBytes (initial b x).state.core.rip.toNat 2 = some [0xD9, b] :=
  Memory.readWith_eq (code b) .execute 0x1000 [0xD9, b] rfl (Memory.install_get _ _ _)

private def retired? : Outcome → Option (BitVec 64 × BitVec 80 × BitVec 80 × BitVec 16 × BitVec 16)
  | .retired m =>
    let x := m.state.x87
    some (m.state.rip, x.regs 3, x.regs 2, x.status, x.tag)
  | _ => none

-- TOP = 3. R3 holds a signaling NaN, R2 holds negative zero. Both tags say "valid".
-- C0 through C3 and IE are set. ES is clear even though IE is unmasked.
private def occupied : X87 :=
  ⟨fun p => if p = 3 then 0x7FFF8000000000000007 else if p = 2 then 0x80000000000000000000 else 42,
    0x5F01, 0x037E, 0xFF0F⟩

-- D9 CF: ST(7) wraps to R2. Both images survive exactly. ES and B become set.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xCF occupied)) =
    some (0x1002, 0x80000000000000000000, 0x7FFF8000000000000007, 0xDD81, 0xFF6F) := by
  rw [(step_swap 7 (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched 0xCF occupied) (by decide) (by decide) (by decide) (by decide)).1]
  decide +kernel

-- D9 C8: both operands name R3. IE is masked. Only R3's tag and C1 change.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xC8 { occupied with control := 0x037F })) =
    some (0x1002, 0x7FFF8000000000000007, 0x80000000000000000000, 0x5D01, 0xFF8F) := by
  rw [step_eq 0 Fpu.pairwiseDisjoint (by simp) (fetched 0xC8 _), fxch_sem]
  decide +kernel

private def underflow : X87 := { occupied with tag := 0xFF3F, status := 0x1A00 }

-- Empty ST(7). Masked invalid substitutes the indefinite for that source alone.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xCF { underflow with control := 0x037F })) =
    some (0x1002, 0xFFFFC000000000000000, 0x7FFF8000000000000007, 0x1841, 0xFFAF) := by
  rw [step_eq 7 Fpu.pairwiseDisjoint (by simp) (fetched 0xCF _), fxch_sem]
  decide +kernel

-- Unmasked invalid holds both images and tags but still retires.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xCF underflow)) =
    some (0x1002, 0x7FFF8000000000000007, 0x80000000000000000000, 0x98C1, 0xFF3F) := by
  rw [step_eq 7 Fpu.pairwiseDisjoint (by simp) (fetched 0xCF _), fxch_sem]
  decide +kernel

example : Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xCF { underflow with status := 0x98C1 }) = .fault (.x87Exception 0x98C1) := by
  rw [step_eq 7 Fpu.pairwiseDisjoint (by simp) (fetched 0xCF _), fxch_sem]
  rfl

example : Silmaril.X86.Features.step (FeatureSet.ofList []) [floatExt, Fpu.ext] 0
    (initial 0xCF { underflow with status := 0x98C1 }) = .featureUD .x87 := by
  rw [step_eq 7 Fpu.pairwiseDisjoint (by simp) (fetched 0xCF _)]
  rfl

/-! ## Axiom checks -/

/-- info: 'Silmaril.Machine.ArchFragment.X86.fxch_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fxch_sem

/-- info: 'Silmaril.Machine.ArchFragment.X86.fxch_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fxch_exec

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fxch.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_eq

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fxch.step_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_swap

end Silmaril.Machine.ArchFragment.X86.Fxch
