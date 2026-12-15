module

public import Silmaril.Machine.ArchFragment.RiscV.Thms
public import Silmaril.Machine.RegisterFragment.Block.Thms
public import Silmaril.Machine.RiscV.Ext.Machine.Defs
import Silmaril.Proofs.Machine.ArchFragment.RiscV.Block

/-! # Fetched RV64I blocks of ADD, ADDI and ADDW -/

public section

namespace Silmaril.Machine.ArchFragment.RiscV

open Silmaril.RiscV (State)
open Silmaril.RiscV.Ext (Compute Instr MState byteDecoder)
open RegisterFragment (Frag)

/-- All register dependencies are threaded through the fragment. Only retirement advances PC. -/
theorem compute_block_eq (code : List InstId) (s : State) :
    Block.run Compute.step (code.map InstId.toCompute) s =
      { Block.run arch.sem code s with pc := s.pc + BitVec.ofNat 64 (4 * code.length) } :=
  Proofs.Machine.ArchFragment.RiscV.compute_block_eq code s

/-- Executable bytes at an aligned PC give exactly one retirement per fragment instruction. -/
theorem run_fetched_block (code : List InstId) (m : MState)
    (aligned : m.core.pc.toNat % 4 = 0)
    (fetched : m.memory.fetchBytes m.core.pc.toNat (4 * code.length) =
      some (byteDecoder.encodeBlock (code.map (Instr.compute ∘ InstId.toCompute)))) :
    Execution.run MState.stepOpt code.length m =
      some ⟨{ Block.run arch.sem code m.core with
        pc := m.core.pc + BitVec.ofNat 64 (4 * code.length) }, m.memory⟩ :=
  Proofs.Machine.ArchFragment.RiscV.run_fetched_block code m aligned fetched

/-- Any arrow into the RV64I fragment supplies the register computation. The PC update
happens after the frame's writeback, even for arrows that expose the incoming PC. -/
theorem run_fetched_block_hom {X : Frag Id} (f : Frag.Hom X arch.toFrag)
    (code : List InstId) (m : MState) (aligned : m.core.pc.toNat % 4 = 0)
    (fetched : m.memory.fetchBytes m.core.pc.toNat (4 * code.length) =
      some (byteDecoder.encodeBlock (code.map (Instr.compute ∘ InstId.toCompute)))) :
    Execution.run MState.stepOpt code.length m =
      some ⟨{ f.frame.lift (Block.run X.sem (code.map f.reindex)) m.core with
        pc := m.core.pc + BitVec.ofNat 64 (4 * code.length) }, m.memory⟩ := by
  erw [← f.run_eq code m.core]
  exact run_fetched_block code m aligned fetched

end Silmaril.Machine.ArchFragment.RiscV
