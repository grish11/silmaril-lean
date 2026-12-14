module

public import Silmaril.Process.LPS.Probes.RVWriteHello.Defs

public section
set_option maxRecDepth 8192

namespace Silmaril.Proofs.Process.LPS.Probes.RVWriteHello

open Silmaril.Process.LPS Silmaril.Process.LPS.Probes
open Machines Data.WriteHello Silmaril.Process.LPS.Probes.RVWriteHello
open Silmaril.RiscV.LPS (MachineState)

private def put (s : MachineState) (r : BitVec 5) (v : Word) : MachineState :=
  { s.setReg r v with pcVal := s.pcVal + 4 }

private theorem image : lpsSegments segs =
    [⟨0x400000, 42, ⟨true, false, true⟩, Silmaril.RiscV.LPS.Segment.bytesData segs[0].bytes⟩] := by
  simp [lpsSegments, segs, lpsSegment, Segment.executable, Segment.readable, Segment.writable]

private def trap (s : MachineState) (n : Word) : MachineState := { s with svcPending := some n }

private def writeState : MachineState :=
  let addr := put (put start 11 0x400000) 11 0x400024
  let args := put (put addr 10 1) 12 6
  trap (put args 17 64) 64

private def result (ds : List Byte) : SyscallEffect :=
  (mkEffect (lenWord ds) [] []).withCopyins [(0x400024, ds.length)]

private def resume (ds : List Byte) : MachineState :=
  riscvLps.advancePastSvc (riscvLps.applyEffect writeState (result ds))

private def exitState (ds : List Byte) : MachineState :=
  trap (put (put (resume ds) 10 0) 17 93) 93

private theorem instr (inp : ProcInput) {s : MachineState} (next : MachineState)
    {evs : List Event} {final : Config riscvLps} (pending : s.svcPending = none)
    (steps : riscvLps.step segs s = .ok ⟨next, []⟩)
    (rest : Star segs syscallSpec noFilter ⟨next, model inp⟩ evs final) :
    Star segs syscallSpec noFilter ⟨s, model inp⟩ evs final :=
  Star.step (isa := riscvLps) (tr := evs)
    (.instr rfl pending (Progress.accountStep_of_noLazy (isa := riscvLps) s next (model inp) [] rfl steps))
    rest

private theorem before (inp : ProcInput) :
    Star (isa := riscvLps) segs syscallSpec noFilter ⟨start, model inp⟩ [] ⟨writeState, model inp⟩ := by
  apply instr inp (put _ 11 0x400000) rfl (by rw [riscvLps_step, image]; rfl)
  apply instr inp (put _ 11 0x400024) rfl (by rw [riscvLps_step, image]; rfl)
  apply instr inp (put _ 10 1) rfl (by rw [riscvLps_step, image]; rfl)
  apply instr inp (put _ 12 6) rfl (by rw [riscvLps_step, image]; rfl)
  apply instr inp (put _ 17 64) rfl (by rw [riscvLps_step, image]; rfl)
  apply instr inp writeState rfl (by rw [riscvLps_step, image]; rfl)
  exact .refl _

private theorem source : writeSource (riscvLps.readByte segs writeState) 0x400024 6 = observed.stdout := by
  change writeSource (lpsInit segs 0x400000 0x1000000 []).readByte _ _ = _
  unfold lpsInit
  rw [image]
  decide +kernel

private theorem writes (inp : ProcInput) (ds : List Byte) (delivered : Probe.WritePrefix observed.stdout ds) :
    SStep (isa := riscvLps) segs syscallSpec noFilter ⟨writeState, model inp⟩ (ds.map (.writeEv 1))
      (.next ⟨resume ds, model inp⟩) := by
  refine .syscall (x8 := 64) (eff := result ds) (model' := model inp) rfl rfl ?_ id rfl
    (Progress.materializeModelAccesses_noLazy _ _ rfl)
  let input := sysInput riscvLps segs writeState 64
  change writeSpecWith accessOkb (fd32 (input.arg 0)) (input.arg 1) (input.arg 2) input _ _
  rw [Probe.write_channel_iff _ _ _ _ (ch := 1) (bs := observed.stdout)
    rfl (by decide) rfl (by decide +kernel) source (by decide)]
  exact ⟨ds, (Probe.writePrefix_iff (by decide +kernel)).mpr delivered, rfl⟩

/-- Isolate the closed fetch from the symbolic return value in the register file. -/
private theorem stepAt (s : MachineState) (pc : Word) (w : BitVec 32)
    (atPc : s.pc = pc) (f : Silmaril.RiscV.LPS.fetchWord (lpsSegments segs) pc = some w) :
    riscvLps.step segs s = ofLpsResult (Silmaril.RiscV.LPS.decodeExecAccesses (lpsSegments segs) s w) := by
  rw [riscvLps_step, stepAccesses_of_lpsFetch (w := w) (by simp [lpsFetch, atPc, f])]

private theorem after (inp : ProcInput) (ds : List Byte) :
    Star (isa := riscvLps) segs syscallSpec noFilter ⟨resume ds, model inp⟩ [.exitEv 0 (model inp).fs]
      ⟨exitState ds, (model inp).withHalted 0⟩ := by
  apply instr inp (put _ 10 0) rfl
    (by rw [stepAt _ 0x400018 0x513 rfl (by rw [image]; rfl)]; rfl)
  apply instr inp (put _ 17 93) rfl
    (by rw [stepAt _ 0x40001c 0x05d00893 rfl (by rw [image]; rfl)]; rfl)
  apply instr inp (exitState ds) rfl
    (by rw [stepAt _ 0x400020 0x73 rfl (by rw [image]; rfl)]; rfl)
  refine Star.step (evs := [.exitEv 0 (model inp).fs]) ?_ (.refl _)
  refine .exit (x8 := 93) (eff := mkEffect 0 [] []) (evs := []) (code := 0)
    (model' := (model inp).withHalted 0) rfl rfl ?_ rfl rfl
  change exitSpec 0 _ _ _
  exact ⟨(), _, [], [], rfl, rfl, rfl⟩

theorem admits_prefix (inp : ProcInput) (ds : List Byte)
    (delivered : Probe.WritePrefix observed.stdout ds) :
    ∃ write resumed final : Config riscvLps,
      Star segs syscallSpec noFilter (initial inp) [] write ∧
      write.ms.svcPending = some 64 ∧
      riscvLps.syscallArgs write.ms = [1, 0x400024, 6, 0, 0, 0] ∧
      SStep segs syscallSpec noFilter write (ds.map (.writeEv 1)) (.next resumed) ∧
      resumed.ms.gpr 0 = lenWord ds ∧ resumed.ms.svcPending = none ∧
      Star segs syscallSpec noFilter resumed [.exitEv 0 (model inp).fs] final ∧
      final.ms.svcPending = some 93 ∧ final.model = (model inp).withHalted 0 :=
  ⟨_, _, _, before inp, rfl, rfl, writes inp ds delivered, rfl, rfl, after inp ds, rfl, rfl⟩

end Silmaril.Proofs.Process.LPS.Probes.RVWriteHello
