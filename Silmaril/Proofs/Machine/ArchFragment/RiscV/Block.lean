module

public import Silmaril.Machine.ArchFragment.RiscV.Thms
public import Silmaril.Machine.RegisterFragment.Block.Thms
public import Silmaril.Machine.RiscV.Ext.Retire.Defs

/-! # Separating register execution from RV64I retirement -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.RiscV

open Silmaril.Machine Silmaril.Machine.ArchFragment.RiscV
open Silmaril.RiscV (State Word)
open Silmaril.RiscV.Ext (Compute Instr MState byteDecoder)

/-- The schema frame reads only registers and writes them back without inspecting the PC. -/
private theorem run_set_pc (code : List InstId) (s : State) (pc : Word) :
    Block.run arch.sem code { s with pc } = { Block.run arch.sem code s with pc } := by
  have h := RegisterFragment.Frag.Hom.run_eq arch.schemaHom code
  exact (h { s with pc }).trans (congrArg (fun t : State => { t with pc }) (h s).symm)

private theorem run_regs (code : List InstId) (s : State) :
    (Block.run Compute.step (code.map InstId.toCompute) s).regs =
      (Block.run arch.sem code s).regs := by
  induction code generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, Block.run_cons, ih, compute_step_eq, run_set_pc, Block.run_cons]

theorem compute_block_eq (code : List InstId) (s : State) :
    Block.run Compute.step (code.map InstId.toCompute) s =
      { Block.run arch.sem code s with pc := s.pc + BitVec.ofNat 64 (4 * code.length) } := by
  have hr := run_regs code s
  have hp := Silmaril.RiscV.Ext.run_pc (code.map InstId.toCompute) s
  rw [List.length_map] at hp
  rw [← hp]
  exact congrArg (fun regs => State.mk regs _) hr

theorem run_fetched_block (code : List InstId) (m : MState)
    (aligned : m.core.pc.toNat % 4 = 0)
    (fetched : m.memory.fetchBytes m.core.pc.toNat (4 * code.length) =
      some (byteDecoder.encodeBlock (code.map (Instr.compute ∘ InstId.toCompute)))) :
    Execution.run MState.stepOpt code.length m =
      some ⟨{ Block.run arch.sem code m.core with
        pc := m.core.pc + BitVec.ofNat 64 (4 * code.length) }, m.memory⟩ := by
  have h := Silmaril.RiscV.Ext.run_compute_block (code.map InstId.toCompute) m aligned
    (by simpa only [List.length_map, List.map_map] using fetched)
  simpa only [List.length_map, compute_block_eq] using h

end Silmaril.Proofs.Machine.ArchFragment.RiscV
