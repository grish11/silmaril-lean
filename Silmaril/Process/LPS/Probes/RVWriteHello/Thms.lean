module

public import Silmaril.Process.LPS.Probes.RVWriteHello.Defs
import Silmaril.Proofs.Process.LPS.Probes.RVWriteHello

public section

namespace Silmaril.Process.LPS.Probes.RVWriteHello

open Machines Data.WriteHello

/-- The literal RV64 table admits the same nonempty prefixes as the x86 probe.
Split the trace at the returning call to observe a0 before the program overwrites it. -/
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
  Silmaril.Proofs.Process.LPS.Probes.RVWriteHello.admits_prefix inp ds delivered

end Silmaril.Process.LPS.Probes.RVWriteHello
