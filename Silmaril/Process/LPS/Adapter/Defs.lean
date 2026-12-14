module

public import Silmaril.Process.LPS.Isa

/-! Machine adapters can assemble the runner's flat `UserIsa` from these parts.
The runner depends only on `Isa`. See [the adapter guide](../../../../docs/LPSAdapters.md). -/

@[expose] public section

namespace Silmaril.Process.LPS.UserIsa

/-- Retirement, traps and architectural faults belong to the step. Keep the
lazy-accounting capability with the producer of the ordered access report. -/
structure Execution (S : Type) where
  step : List Segment → S → MachineResult (AccessReport S)
  reportsAccesses : Bool

/-- Syscall views and updates of the same memory that instruction execution uses. -/
structure Memory (S : Type) where
  readByte : List Segment → S → Word → Option Byte
  writableByte : List Segment → S → Word → Option Byte
  applyMemory : S → SyscallEffect → S

/-- Interpret the trap left by the step, install the architectural result
(including any register side effects), and resume after a returning call. -/
structure SyscallABI (S : Type) where
  svcPending : S → Option Word
  syscallArgs : S → List Word
  setResult : S → Word → S
  advancePastSvc : S → S

/-- Hooks for launching a machine with an already constructed entry stack. -/
structure Launch (S : Type) where
  init : List Segment → (pc : Nat) → (sp : Word) → (stack : List Byte) → S
  entryFetchable : List Segment → Nat → Bool
  addressSpace : VaSize → AddressSpaceProfile

/-- A common state index enforces type agreement only. The step and ABI must
agree on trap state and numbering. The memory views, effects and launch image
must agree with the step's memory and reported ranges. -/
structure Parts (S : Type) where
  execution : Execution S
  memory : Memory S
  abi : SyscallABI S
  launch : Launch S

/-- Project to the runner's interface. The ABI sees the original arguments
and must preserve memory. The memory update must preserve the resulting
registers and pending trap. The runner advances separately. -/
def Parts.toUserIsa {S : Type} (p : Parts S) : UserIsa where
  State := S
  step := p.execution.step
  reportsAccesses := p.execution.reportsAccesses
  svcPending := p.abi.svcPending
  syscallArgs := p.abi.syscallArgs
  readByte := p.memory.readByte
  writableByte := p.memory.writableByte
  applyEffect s eff := p.memory.applyMemory (p.abi.setResult s eff.ret) eff
  advancePastSvc := p.abi.advancePastSvc
  init := p.launch.init
  entryFetchable := p.launch.entryFetchable
  addressSpace := p.launch.addressSpace

/-- A flat adapter exposes only the combined effect. To factor one, supply the
two updates explicitly and check their composition against `applyEffect`. -/
def toParts (isa : UserIsa) (setResult : isa.State → Word → isa.State)
    (applyMemory : isa.State → SyscallEffect → isa.State) : Parts isa.State where
  execution := ⟨isa.step, isa.reportsAccesses⟩
  memory := ⟨isa.readByte, isa.writableByte, applyMemory⟩
  abi := ⟨isa.svcPending, isa.syscallArgs, setResult, isa.advancePastSvc⟩
  launch := ⟨isa.init, isa.entryFetchable, isa.addressSpace⟩

theorem toParts_toUserIsa (isa : UserIsa) (setResult : isa.State → Word → isa.State)
    (applyMemory : isa.State → SyscallEffect → isa.State)
    (h : ∀ s eff, applyMemory (setResult s eff.ret) eff = isa.applyEffect s eff) :
    (isa.toParts setResult applyMemory).toUserIsa = isa :=
  congrArg (fun f => { isa with applyEffect := f }) (funext fun s => funext (h s))

theorem Parts.toUserIsa_toParts {S : Type} (p : Parts S) :
    p.toUserIsa.toParts p.abi.setResult p.memory.applyMemory = p := rfl

end Silmaril.Process.LPS.UserIsa
