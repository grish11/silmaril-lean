module

import Silmaril.Machine.ArchFragment.RiscV.Block.Thms

/-! # RV64I retirement at the end of the address space -/

namespace Silmaril.Machine.ArchFragment.RiscV

open Silmaril.Process (Memory)
open Silmaril.RiscV.Ext (Instr MState byteDecoder)

private def code : List InstId := [.addi 2 0 1, .addw 1 1 2, .add 0 1 2]

private def bytes : List (BitVec 8) :=
  [0x13, 0x01, 0x10, 0x00, 0xBB, 0x80, 0x20, 0x00, 0x33, 0x80, 0x20, 0x00]

/-- The final instruction fits. The next PC wraps. The backing slot for x0 is nonzero. -/
private def initial : MState where
  core := ⟨fun r => if r = 1 then 0x7FFFFFFF else 42, 0xFFFFFFFFFFFFFFF4⟩
  memory := {
    regions := [⟨0xFFFFFFFFFFFFFFF4, 12, ⟨false, false, true⟩⟩]
    bytes := Memory.install ∅ 0xFFFFFFFFFFFFFFF4 bytes }

private theorem fetched :
    initial.memory.fetchBytes initial.core.pc.toNat (4 * code.length) =
      some (byteDecoder.encodeBlock (code.map (Instr.compute ∘ InstId.toCompute))) :=
  Memory.readWith_eq initial.memory .execute 0xFFFFFFFFFFFFFFF4 bytes (by decide)
    (Memory.install_get _ _ _)

private def finalCore : Silmaril.RiscV.State :=
  { Block.run arch.sem code initial.core with pc := 0 }

example : Execution.run MState.stepOpt 3 initial = some ⟨finalCore, initial.memory⟩ :=
  run_fetched_block code initial (by decide) fetched

example : finalCore.read 1 = 0xFFFFFFFF80000000 ∧ finalCore.read 2 = 1 ∧
    finalCore.read 0 = 0 ∧ finalCore.regs 0 = 42 := by
  decide +kernel

/-- Execute the same bytes through the schema arrow. -/
example : Execution.run MState.stepOpt 3 initial =
    some ⟨{ arch.regs.lift (Block.run arch.toLayoutFrag.sem code) initial.core with pc := 0 },
      initial.memory⟩ :=
  run_fetched_block_hom arch.schemaHom code initial (by decide) fetched

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.Hom.run_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RegisterFragment.Frag.Hom.run_eq

/-- info: 'Silmaril.Machine.ArchFragment.RiscV.compute_block_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compute_block_eq

/-- info: 'Silmaril.Machine.ArchFragment.RiscV.run_fetched_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_fetched_block

/-- info: 'Silmaril.Machine.ArchFragment.RiscV.run_fetched_block_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_fetched_block_hom

end Silmaril.Machine.ArchFragment.RiscV
