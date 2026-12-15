module

public import Silmaril.Process.LPS.Probes.Data.WriteHello

public section
set_option maxRecDepth 8192

namespace Silmaril.Proofs.Process.LPS.Probes.WriteHello

open Silmaril.Process.LPS Silmaril.Process.LPS.Probes Data.WriteHello

theorem admits_prefix (checked : probe.Checked) (ds : List Byte)
    (delivered : Probe.WritePrefix ((probe.bytes.drop 154).take 6) ds) :
    ∃ final, Run probe.segs spec noFilter probe.initial
      [⟨1, [1, 0x40009a, 6, 0, 0, 0], some (lenWord ds)⟩,
       ⟨60, [0, 0x40009a, 6, 0, 0, 0], none⟩]
      (ds.map (.writeEv 1) ++ [.exitEv 0 probe.initial.model.fs]) (.halt final) ∧
      final.model = probe.initial.model.withHalted 0 := by
  apply Exists.intro
  constructor
  · rw [Probe.initial_at]
    probe_instr 120 5 (.movI32 .rax 1)
    probe_instr 125 5 (.movI32 .rdi 1)
    probe_instr 130 5 (.movI32 .rsi 0x40009a)
    probe_instr 135 5 (.movI32 .rdx 6)
    probe_trap 140
    probe_write 154 6 with ds
    probe_instr 142 5 (.movI32 .rax 60)
    probe_instr 147 5 (.movI32 .rdi 0)
    probe_trap 152
    probe_exit 0
  · rfl

end Silmaril.Proofs.Process.LPS.Probes.WriteHello
