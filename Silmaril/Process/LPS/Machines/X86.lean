module

public import Silmaril.Process.LPS.Adapter.Defs
public import Silmaril.Process.LPS.Machines.ProcessMemory
public import Silmaril.X86.Ext.Machine
public import Silmaril.Process.LPS.Machines.X86Accesses

/-!
# Silmaril's x86-64 machine under the LPS process layer

`x86Ext : UserIsa` runs Silmaril's handwritten x86-64 machine `X86.Ext.MState` as an LPS
process. This is a new instance: LPS models riscv64 only.

* `syscall` (`0F 05`): `X86.Ext` does not decode it, so the adapter recognises the two
  executable bytes at RIP and sets the pending syscall from RAX. Arguments are RDI, RSI, RDX,
  R10, R8, R9; the result goes to RAX; RIP advances by 2, RCX receives the return address and
  R11 the RFLAGS image (`syscall`, Intel SDM Vol. 2B). The model's status flags may be
  architecturally undefined; a `syscall` executed with an undefined flag is `unmodeled`,
  since the value R11 receives would then be unknown. RFLAGS bits the model does not hold are
  taken as their user-mode values (bit 1 and IF set, the others clear).
* Numbering: x86-64 numbers its calls differently (`arch/x86/entry/syscalls/syscall_64.tbl`).
  The legacy adapter renumbers the calls whose LPS specification is translated and does not depend
  on an architecture-specific structure layout; every other number maps outside the table and
  is `unmodeled` (fail closed).
* Outcomes: UD2, divide errors, data faults and fetch faults are deaths (`fault`); bytes
  outside the model and conditions on undefined flags are `unmodeled`; RET is an ordinary
  instruction.
* The legacy adapter reports no accesses and fails closed while lazy reservations exist.
  It retains the LPS Sv48 boundary. `x86ExtNative` keeps raw numbers, reports consumed fetch
  and successful data spans, and uses the four-level x86 address boundary.
-/

@[expose] public section

namespace Silmaril.Process.LPS.Machines

open Silmaril.X86 (Reg MState Flags)

/-- The x86-64 machine state with LPS's pending-syscall slot. -/
structure X86State where
  m : MState
  pending : Option Word

/-- x86-64 syscall numbers of the translated, layout-independent LPS arms, with their
asm-generic numbers. -/
def x86SyscallMap : List (Nat × Nat) :=
  [ (0, 63), (1, 64), (3, 57), (9, 222), (11, 215), (12, 214), (39, 172), (60, 93), (61, 260),
    (102, 174), (104, 176), (107, 175), (108, 177), (186, 178), (218, 96), (231, 94),
    (318, 278) ]

/-- Renumber an x86-64 syscall; unknown numbers map outside the table. -/
def x86Renumber (n : Word) : Word :=
  match x86SyscallMap.find? (·.1 = n.toNat) with
  | some (_, g) => BitVec.ofNat 64 g
  | none => BitVec.ofNat 64 (2 ^ 63 + n.toNat % 2 ^ 32)

/-- The RFLAGS image `syscall` stores in R11, when every status flag is defined. -/
def rflagsImage (f : Flags) : Option Word := do
  let cf ← f.carry
  let pf ← f.parity
  let af ← f.adjust
  let zf ← f.zero
  let sf ← f.sign
  let of ← f.overflow
  let bit (b : Bool) (k : Nat) : Word := if b then BitVec.ofNat 64 (2 ^ k) else 0
  pure (bit cf 0 ||| bit true 1 ||| bit pf 2 ||| bit af 4 ||| bit zf 6 ||| bit sf 7 |||
    bit true 9 ||| bit of 11)

/-- One instruction, with LPS's outcome split. -/
def x86Step (s : X86State) : MachineResult (AccessReport X86State) :=
  if s.m.memory.fetchBytes s.m.core.rip.toNat 2 = some [0x0f, 0x05] then
    match rflagsImage s.m.core.flags with
    | none => .unmodeled
    | some _ => .ok ⟨{ s with pending := some (x86Renumber (s.m.core.read .rax)) }, []⟩
  else
    match Silmaril.X86.Ext.step 0 s.m with
    | .retired next => .ok ⟨⟨next, none⟩, []⟩
    | .returned final => .ok ⟨⟨final, none⟩, []⟩
    | .trapped => .fault
    | .undefinedCondition _ => .unmodeled
    | .divideFault => .fault
    | .dataFault _ => .fault
    | .fetchFault => .fault
    | .undecodable => .unmodeled

/-- Step past `syscall`: RIP advances by 2, RCX gets the return address, R11 the RFLAGS
image. -/
def x86AdvancePastSvc (s : X86State) : X86State :=
  let next := s.m.core.rip + 2
  let core := ((s.m.core.write .rcx next).write .r11
    ((rflagsImage s.m.core.flags).getD 0))
  ⟨{ s.m with core := { core with rip := next } }, none⟩

/-- Both x86 profiles expose the same permissioned process memory. -/
def x86Memory : UserIsa.Memory X86State where
  readByte _ s := viewByte s.m.memory .read
  writableByte _ s := viewByte s.m.memory .write
  applyMemory s eff := { s with m.memory := applyMemoryEffect s.m.memory eff }

/-- Argument registers and continuation shared by the two profiles. -/
def x86LegacyABI : UserIsa.SyscallABI X86State where
  svcPending s := s.pending
  syscallArgs s := [.rdi, .rsi, .rdx, .r10, .r8, .r9].map s.m.core.read
  setResult s ret := { s with m.core := s.m.core.write .rax ret }
  advancePastSvc := x86AdvancePastSvc

/-- Install the entry stack supplied by the launcher. -/
def x86Init (segs : List Segment) (pc : Nat) (sp : Word) (stack : List Byte) : X86State :=
  ⟨⟨({ regs := fun _ => 0, rip := BitVec.ofNat 64 pc
       flags := ⟨some false, some false, some false, some false, some false, some false⟩ } :
      Silmaril.X86.State).write .rsp sp,
    initialMemory segs sp stack⟩, none⟩

def x86EntryFetchable (segs : List Segment) (pc : Nat) : Bool :=
  match Silmaril.X86.Ext.fetch (initialMemory segs 0 []) pc with
  | .decoded _ _ => true
  | _ => (initialMemory segs 0 []).fetchBytes pc 2 = some [0x0f, 0x05]

def x86LegacyParts : UserIsa.Parts X86State where
  execution := ⟨fun _ => x86Step, false⟩
  memory := x86Memory
  abi := x86LegacyABI
  launch := ⟨x86Init, x86EntryFetchable, fun _ => legacySv48AddressSpace⟩

/-- Silmaril's renumbered x86-64 `Ext` machine as an LPS user machine. -/
def x86Ext : UserIsa := x86LegacyParts.toUserIsa

/-- Compare every field with the flat legacy adapter, including the joint update. -/
theorem x86Ext_recompose : x86Ext =
    { State := X86State
      step := fun _ => x86Step
      svcPending := X86State.pending
      syscallArgs := fun s => [.rdi, .rsi, .rdx, .r10, .r8, .r9].map s.m.core.read
      readByte := fun _ s => viewByte s.m.memory .read
      writableByte := fun _ s => viewByte s.m.memory .write
      applyEffect := fun s eff =>
        ⟨⟨s.m.core.write .rax eff.ret, applyMemoryEffect s.m.memory eff⟩, s.pending⟩
      advancePastSvc := x86AdvancePastSvc
      init := x86Init
      reportsAccesses := false
      entryFetchable := x86EntryFetchable } := rfl

/-- The original renumbered, non-reporting adapter is retained exactly.
Native adapters below use their own syscall table and address-space profile. -/
abbrev x86ExtLegacy : UserIsa := x86Ext

abbrev x86StepLegacy := x86Step

/-- Map the complete local executor result, retaining a successful data-span
report. No failed instruction reports a partially updated state. -/
def x86ExecResult (accesses : List (Word × Nat)) :
    Silmaril.X86.Ext.Result → MachineResult (AccessReport X86State)
  | .ok core memory => .ok ⟨⟨⟨core, memory⟩, none⟩, accesses⟩
  | .dataFault | .divideError | .trap => .fault
  | .undefinedCondition _ => .unmodeled

/-- Native x86 numbers are retained in the pending slot. The native syscall
table, rather than an ISA-side renumbering hack, interprets that slot. -/
def x86NativeStep (s : X86State) : MachineResult (AccessReport X86State) :=
  if s.m.memory.fetchBytes s.m.core.rip.toNat 2 = some [0x0f, 0x05] then
    match rflagsImage s.m.core.flags with
    | none => .unmodeled
    | some _ => .ok ⟨{ s with pending := some (s.m.core.read .rax) }, [(s.m.core.rip, 2)]⟩
  else
    match Silmaril.X86.Ext.fetch s.m.memory s.m.core.rip.toNat with
    | .undecodable => .unmodeled
    | .truncated => .fault
    | .decoded instruction length =>
      x86ExecResult ((s.m.core.rip, length) :: X86Accesses.canonical s.m.core length instruction)
        (Silmaril.X86.Ext.exec instruction s.m.core s.m.memory length)

theorem x86NativeStep_of_fetch (s : X86State) {bytes : List Byte}
    {instruction : Silmaril.X86.Ext.Instr} {length : Nat}
    (notSyscall : s.m.memory.fetchBytes s.m.core.rip.toNat 2 ≠ some [0x0f, 0x05])
    (fetched : s.m.memory.fetchBytes s.m.core.rip.toNat length = some bytes)
    (decoded : Silmaril.X86.Ext.decode bytes = some (instruction, length)) :
    x86NativeStep s = x86ExecResult ((s.m.core.rip, length) :: X86Accesses.canonical s.m.core length instruction)
      (Silmaril.X86.Ext.exec instruction s.m.core s.m.memory length) := by
  rw [x86NativeStep, ite_eq_right notSyscall,
    Silmaril.X86.Ext.fetch_eq_decoded_iff.mpr ⟨bytes, fetched, decoded⟩]

/-- Architectural side effect of a successful native ARCH_SET_FS. The syscall
specification separately checks the operation, address and return value.
Arguments are sampled before writing RAX or applying memory effects. Other
calls (including a refused ARCH_SET_FS) cannot change FS base here. -/
def x86ApplyEffectNative (s : X86State) (effect : SyscallEffect) : X86State :=
  let core := s.m.core.write .rax effect.ret
  let core := if s.pending = some 158 ∧ s.m.core.read .rdi = 0x1002 ∧ effect.ret = 0 then
      { core with fsBase := s.m.core.read .rsi }
    else core
  ⟨⟨core, applyMemoryEffect s.m.memory effect⟩, s.pending⟩

/-- Sample ARCH_SET_FS arguments before installing the return value. -/
def x86NativeABI : UserIsa.SyscallABI X86State :=
  { x86LegacyABI with setResult := fun s ret =>
      let core := s.m.core.write .rax ret
      let core := if s.pending = some 158 ∧ s.m.core.read .rdi = 0x1002 ∧ ret = 0 then
          { core with fsBase := s.m.core.read .rsi }
        else core
      { s with m.core := core } }

def x86NativeParts : UserIsa.Parts X86State where
  execution := ⟨fun _ => x86NativeStep, true⟩
  memory := x86Memory
  abi := x86NativeABI
  launch := ⟨x86Init, x86EntryFetchable, fun _ => x86AddressSpace⟩

/-- Canonical local x86 with consumed instruction-fetch and successful data
span reports, raw native
syscall numbers and the four-level Linux x86 address-space bound. REP/string
operations are not in this decoder and remain explicitly unmodeled. This does
not establish correspondence to hardware or to an external x86 semantics. -/
def x86ExtNative : UserIsa := x86NativeParts.toUserIsa

/-- The native assembly equals the previous flat override, including its
independently specified combined RAX, FS-base and memory effect. -/
theorem x86ExtNative_recompose : x86ExtNative =
    { x86Ext with
      step := fun _ => x86NativeStep
      applyEffect := x86ApplyEffectNative
      reportsAccesses := true
      addressSpace := fun _ => x86AddressSpace } := rfl

/-- Symbolic launch proofs can expose the initializer without unfolding the adapter. -/
theorem x86ExtNative_init (segs : List Segment) (pc : Nat) (sp : Word) (stack : List Byte) :
    x86ExtNative.init segs pc sp stack = x86Init segs pc sp stack := rfl

theorem x86NativeStep_syscall (s : X86State)
    (fetched : s.m.memory.fetchBytes s.m.core.rip.toNat 2 = some [0x0f, 0x05])
    (defined : (rflagsImage s.m.core.flags).isSome = true) :
    x86NativeStep s = .ok ⟨{ s with pending := some (s.m.core.read .rax) }, [(s.m.core.rip, 2)]⟩ := by
  rw [x86NativeStep, ite_eq_left fetched]
  cases flags : rflagsImage s.m.core.flags with
  | none => simp [flags] at defined
  | some word => rfl

theorem x86ApplyEffectNative_setFs (s : X86State) (effect : SyscallEffect)
    (pending : s.pending = some 158) (operation : s.m.core.read .rdi = 0x1002)
    (success : effect.ret = 0) :
    (x86ApplyEffectNative s effect).m.core.fsBase = s.m.core.read .rsi := by
  simp [x86ApplyEffectNative, pending, operation, success]

theorem x86ApplyEffectNative_preservesFs (s : X86State) (effect : SyscallEffect)
    (other : ¬ (s.pending = some 158 ∧ s.m.core.read .rdi = 0x1002 ∧ effect.ret = 0)) :
    (x86ApplyEffectNative s effect).m.core.fsBase = s.m.core.fsBase := by
  simp only [x86ApplyEffectNative, ite_eq_right other, Silmaril.X86.State.write_fsBase]

end Silmaril.Process.LPS.Machines
