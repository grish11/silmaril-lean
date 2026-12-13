module

import Silmaril.Machine.ArchFragment.X86.Fadd.Thms

/-! # FADD at the end of an executable region -/

namespace Silmaril.Machine.ArchFragment.X86.Fadd

open Silmaril.Process (Memory)
open Silmaril.X86.Features
open Silmaril.X86.Features.FeatureSet (baseline64)

private def code (b : BitVec 8) : Memory :=
  ⟨[⟨0x1000, 2, ⟨true, false, true⟩⟩], Memory.install ∅ 0x1000 [0xD8, b]⟩

private def initial (b : BitVec 8) (x : X87) : MState :=
  let core : Silmaril.X86.State :=
    { regs := fun _ => 0, rip := 0x1000, flags := ⟨none, none, none, none, none, none⟩ }
  ⟨(State.ofCore core).setX87 x, code b⟩

private theorem fetched (b : BitVec 8) (x : X87) :
    (initial b x).memory.fetchBytes (initial b x).state.core.rip.toNat 2 = some [0xD8, b] :=
  Memory.readWith_eq (code b) .execute 0x1000 [0xD8, b] rfl (Memory.install_get _ _ _)

private def retired? : Outcome → Option (BitVec 64 × BitVec 80 × BitVec 80 × BitVec 16 × BitVec 16)
  | .retired m =>
    let x := m.state.x87
    some (m.state.rip, x.regs 3, x.regs 2, x.status, x.tag)
  | _ => none

-- TOP = 3. ST(7) wraps to R2. Both occupied tags disagree with the normal images.
private def pair (a b : BitVec 80) (cw : BitVec 16 := 0x037F) (sw : BitVec 16 := 0x5F04) : X87 :=
  ⟨fun p => if p = 3 then a else if p = 2 then b else 42, sw, cw, 0xFF9F⟩

-- D8 C7. 1 + 1.5 = 2.5 exactly. Old ZE and PE survive, C1 clears.
private def exactPair := pair 0x3FFF8000000000000000 0x3FFFC000000000000000 0x037F 0x5F24

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xC7 exactPair)) =
    some (0x1002, 0x4000A000000000000000, 0x3FFFC000000000000000, 0x5D24, 0xFF1F) := by
  rw [(step_sum 7 (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched 0xC7 exactPair) (by decide) (by decide +kernel)).1]
  decide +kernel

-- Halfway, even lower neighbor. PE sets but C1 clears.
private def tieDown := pair 0x3FFF8000000000000000 0x3FFF8000000000000001

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xC7 tieDown)) =
    some (0x1002, 0x40008000000000000000, 0x3FFF8000000000000001, 0x5D24, 0xFF1F) := by
  rw [(step_sum 7 (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched 0xC7 tieDown) (by decide) (by decide +kernel)).1]
  decide +kernel

-- Negative halfway sum. Magnitude increases. With PE unmasked, ES and B set on delivery.
private def tieUp := pair 0xBFFF8000000000000000 0xBFFF8000000000000003 0x035F 0x5D04

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xC7 tieUp)) =
    some (0x1002, 0xC0008000000000000002, 0xBFFF8000000000000003, 0xDFA4, 0xFF1F) := by
  rw [(step_sum 7 (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched 0xC7 tieUp) (by decide) (by decide +kernel)).1]
  decide +kernel

-- D8 C0. Aliased operands at the upper bound double to the largest finite value.
private def largest := pair 0x7FFDFFFFFFFFFFFFFFFF 0

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial 0xC0 largest)) =
    some (0x1002, 0x7FFEFFFFFFFFFFFFFFFF, 0, 0x5D04, 0xFF1F) := by
  rw [(step_sum 0 (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched 0xC0 largest) (by decide) (by decide +kernel)).1]
  decide +kernel

-- Evaluate the packed arithmetic directly at the lower exponent bound.
-- A halfway sum rounds up to an even normal, with PE and C1 but no tininess.
example : Fpu.addVals 64 .nearest 0x00018000000000000000 0x00018000000000000003 false =
    ⟨0x00028000000000000002, { pe := true }, true, false⟩ := by decide +kernel

-- Guard boundaries. No numerical agreement is asserted outside the domain.
example : ¬ Domain 7 { tieDown with control := 0x027F } ∧
    ¬ Domain 7 { tieDown with control := 0x077F } ∧
    ¬ Domain 0 (pair 0x7FFE8000000000000000 0) ∧
    ¬ Domain 0 (pair 0x00008000000000000000 0) := by decide +kernel

/-! ## Axiom checks -/

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fadd.addVals_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addVals_eq

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fadd.sum_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_std

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fadd.sem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sem_eq

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fadd.step_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_sum

end Silmaril.Machine.ArchFragment.X86.Fadd
