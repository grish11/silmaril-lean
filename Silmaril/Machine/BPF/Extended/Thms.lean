module

public import Silmaril.Machine.BPF.Extended.Defs
import Silmaril.Proofs.Machine.BPF.Extended.Core
import Silmaril.Proofs.Machine.BPF.Extended.Execution

public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended
variable {H K σ : Type} {cfg : Config} {p : Program H K}
variable {env env' : Environment H K σ} {s : State σ} {n : Nat}

/-! ### Word and memory operations -/

theorem alu32_bound (op : Alu) (x y : Word) : (alu .w32 op x y).toNat < 2^32 :=
  Proofs.Machine.BPF.Extended.alu32_bound op x y

theorem alu_zero_divisor (w : Width) (x : Word) :
    alu w .div x 0 = 0 ∧ alu w .sdiv x 0 = 0 ∧
    alu w .mod x 0 = (x.setWidth (bits w)).setWidth 64 ∧
    alu w .smod x 0 = (x.setWidth (bits w)).setWidth 64 :=
  Proofs.Machine.BPF.Extended.alu_zero_divisor w x

theorem store_eq {m t : Memory} {order : Endian} {aligned : Bool}
    {size : Size} {addr value : Word} (h : m.store order aligned size addr value = .ok t) :
    t = m.replace addr.toNat (bytes size)
      (fun i => .rw (byteAt value (lane order (bytes size) i))) :=
  Proofs.Machine.BPF.Extended.store_eq h

theorem store_inside {m t : Memory} {order : Endian} {aligned : Bool}
    {size : Size} {addr value : Word} (h : m.store order aligned size addr value = .ok t)
    (i : Nat) (inside : i < bytes size) :
    t (addr.toNat + i) = .rw (byteAt value (lane order (bytes size) i)) := by
  simp [store_eq h, Memory.replace, inside]

theorem store_outside {m t : Memory} {order : Endian} {aligned : Bool}
    {size : Size} {addr value : Word} (h : m.store order aligned size addr value = .ok t)
    (i : Nat) (outside : ¬ (addr.toNat ≤ i ∧ i < addr.toNat + bytes size)) :
    t i = m i := by simp [store_eq h, Memory.replace, outside]

theorem frame_other (m : Memory) (cell : Cell) {a b offset : Nat}
    (different : a ≠ b) (within : offset < frameSize) :
    m.frame a cell (frameBase b + offset) = m (frameBase b + offset) :=
  Proofs.Machine.BPF.Extended.frame_other m cell different within

theorem write_fp (v : Word) : s.write 10 v = .error (.rejected (.register 10)) := rfl

theorem coreStep_preserves (cfg : Config) (i : Core) (s : State σ) :
    (coreStep cfg i s).state.world.shared = s.world.shared ∧
      (coreStep cfg i s).state.world.packet = s.world.packet :=
  Proofs.Machine.BPF.Extended.coreStep_preserves cfg i s

theorem coreStep_error {i : Core} {e : Fault} (h : execCore cfg i s = .error e) :
    coreStep cfg i s = .stop (.fault e) s := by simp [coreStep, h]

/-! ### Instruction boundaries and external calls -/

theorem fetch_continuation (dst : Reg) (v : Wide) :
    fetch (.core (.wide dst v) :: p) 1 = none := rfl

theorem step_badPC (h : fetch p s.pc = none) (r : StepResult σ) :
    Step cfg p env s r ↔ r = .stop (.fault (.ub .badPC)) s := by
  simp [Step, dispatch, h]

theorem step_core {i : Core} (h : fetch p s.pc = some (.core i)) (r : StepResult σ) :
    Step cfg p env s r ↔ r = coreStep cfg i s := by simp [Step, dispatch, h]

theorem step_call {req : Request H K σ} (h : dispatch cfg p s = .call req)
    (r : StepResult σ) :
    Step cfg p env s r ↔ ∃ reply, env req reply ∧ r = resume s reply := by simp [Step, h]

theorem resume_world (v : Word) (world : World σ) :
    (resume s (.returned v world)).state.world = world := rfl

theorem resume_saved (v : Word) (world : World σ) (i : Reg) (h : 6 ≤ i.toNat) :
    (resume s (.returned v world)).state.regs i = s.regs i := by
  have nz : i ≠ 0 := by intro e; subst i; contradiction
  simp only [resume, StepResult.state, Registers.returned, ite_eq_right nz,
    ite_eq_right (show ¬ i.toNat ≤ 5 by omega)]

theorem leave_caller (v : Word) {f : Frame} {fs : List Frame} (h : s.callers = f :: fs) :
    leave s v = .next
      { pc := f.returnPC, regs := f.saved.returned v, callers := fs,
        world := { s.world with memory := s.world.memory.frame (fs.length + 1) .unmapped } } := by
  simp [leave, h, State.withMemory]

/-! ### Adequacy and monotonicity -/

theorem step_iff (r : StepResult σ) :
    Step cfg p env s r ↔ ∃ choose, Admits cfg p env choose s ∧ step cfg p choose s = r :=
  Proofs.Machine.BPF.Extended.step_iff r

theorem follows_of_allowed (d : Driver H K σ) (h : ∀ i req, env req (d i req)) :
    Follows cfg p env d n s :=
  Proofs.Machine.BPF.Extended.follows_of_allowed d h

theorem run_sound (d : Driver H K σ) (h : Follows cfg p env d n s) :
    Run cfg p env n s (run cfg p d n s) :=
  Proofs.Machine.BPF.Extended.run_sound d h

/-- Exact, including the terminal state or the suspended state on exhaustion.
The environment need not be total, finite or deterministic. -/
theorem run_iff (r : RunResult σ) :
    Run cfg p env n s r ↔ ∃ d, Follows cfg p env d n s ∧ run cfg p d n s = r :=
  Proofs.Machine.BPF.Extended.run_iff r

theorem step_mono (h : ∀ req reply, env req reply → env' req reply)
    {r : StepResult σ} (edge : Step cfg p env s r) : Step cfg p env' s r :=
  Proofs.Machine.BPF.Extended.step_mono h edge

theorem run_mono (h : ∀ req reply, env req reply → env' req reply)
    {r : RunResult σ} (path : Run cfg p env n s r) : Run cfg p env' n s r :=
  Proofs.Machine.BPF.Extended.run_mono h path

theorem run_stop_add {d : Driver H K σ} {why : Stop} {t : State σ}
    (h : run cfg p d n s = .stop why t) (k : Nat) :
    run cfg p d (n + k) s = .stop why t :=
  Proofs.Machine.BPF.Extended.run_stop_add h k

end Silmaril.Machine.BPF.Extended
