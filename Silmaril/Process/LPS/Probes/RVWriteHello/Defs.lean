module

public import Silmaril.Process.LPS.Probes.Data.WriteHello
public import Silmaril.Process.LPS.Machines.RiscVLPS

/-! A small RV64 model fixture for the same message as the recorded x86 probe.
The entry is a bare RX segment with an empty stack block. No ELF or host
observation is asserted for these bytes. -/

@[expose] public section

namespace Silmaril.Process.LPS.Probes.RVWriteHello

open Machines Data.WriteHello
open Silmaril.RiscV.LPS (MachineState)

def segs : List Segment :=
  [⟨0x400000, 42, "rx",
    [0x97, 0x05, 0, 0,    -- auipc a1, 0
     0x93, 0x85, 0x45, 2, -- addi a1, a1, 36
     0x13, 0x05, 0x10, 0, -- li a0, 1
     0x13, 0x06, 0x60, 0, -- li a2, 6
     0x93, 0x08, 0, 4,    -- li a7, 64
     0x73, 0, 0, 0,       -- ecall
     0x13, 0x05, 0, 0,    -- li a0, 0
     0x93, 0x08, 0xd0, 5, -- li a7, 93
     0x73, 0, 0, 0] ++ observed.stdout⟩]

def start : MachineState := riscvLps.init segs 0x400000 0x1000000 []

def model (inp : ProcInput) : Model :=
  riscvLps.initModel (segmentsReserved segs) 0x401000 0x800000 0x1000000 sourceAllocLimit inp

def initial (inp : ProcInput) : Config riscvLps := ⟨start, model inp⟩

end Silmaril.Process.LPS.Probes.RVWriteHello
