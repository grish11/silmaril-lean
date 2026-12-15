module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Encoding
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Refinement
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Replay

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

/-- Exact admitted argument words. Alignment and range come from the decoded address. -/
theorem decode_iff (mode : Mode) (nr : Nat) (xs : List Reg) (r : Request) :
    decode mode nr xs = some r ↔ nr = nrFutex ∧
      ∃ ptr rest, xs = ptr :: opcode mode r.op :: r.val :: rest ∧
        ptr.toNat = r.addr.val ∧
        (match r.op with
          | .wait => rest.head? = some 0
          | .wake => 0 < r.val.toNat ∧ r.val.toNat < 2^31) :=
  Proofs.decode_iff mode nr xs r

/-- The process byte comparison tests exactly the low 32 bits of the register. -/
theorem matches_iff (m : Mem) (a : Addr) (v : Reg) :
    readMem m a.val 4 = some (lowBytes v) ↔ Futex.readWord m a = some (v.setWidth 32) :=
  Proofs.matches_iff m a v

/-- A partial read is neither a mismatch nor a successful comparison. -/
theorem missing_iff (m : Mem) (a : Addr) :
    readMem m a.val 4 = none ↔ Futex.readWord m a = none :=
  Proofs.missing_iff m a

/-- Both mismatch tests require a readable word. -/
theorem differs_iff (m : Mem) (a : Addr) (v : Reg) :
    (∃ bs, readMem m a.val 4 = some bs ∧ bs ≠ lowBytes v) ↔
    (∃ y, Futex.readWord m a = some y ∧ y ≠ v.setWidth 32) :=
  Proofs.differs_iff m a v

variable {K T S : Type} {mode : Mode} {key : Addr → Option K} {t : T}
variable {m m' : Mem} {w w' u u' : Futex.Slots T}
variable {d : Cmd} {v : Option Reg} {e : Futex.Event T}

section
variable [DecidableEq T]

/-- The process list guards imply Sail selection when the wake also fills its bound
or exhausts the queue. The same number of distinct threads is counted. -/
theorem selection_of_wakes {waiting : T → Prop} {w : Futex.Slots T} {a : Addr} {n : Nat}
    {ws : List T} (slots : ∀ u, waiting u ↔ w u = .pending a)
    (pick : ws.Nodup ∧ ws.length ≤ n ∧ ∀ u ∈ ws, waiting u)
    (full : ws.length = n ∨ ∀ u, waiting u → u ∈ ws) :
    Futex.Selection w a n ws.toFinset ∧ ws.toFinset.card = ws.length :=
  Proofs.selection_of_wakes slots pick full

/-- The ABI step determines a legal abstract command and reply with the same event and slots. -/
theorem step_sound (keys : KeyUnique key) (h : Step mode key m w t d v e w') :
    ∃ c r, Translates mode d v c r ∧ Futex.Observes t c r e ∧ Futex.Step m w e w' :=
  Proofs.step_sound keys h

/-- Soundness for any shared snapshot, preserving both endpoints. -/
theorem handler_sound {shared : S → Mem} {x y : S × Futex.Slots T}
    (keys : KeyUnique key) (h : handler mode key shared t d v e x y) :
    ∃ c r, Translates mode d v c r ∧ Futex.handler shared t c r e x y :=
  Proofs.handler_sound keys h

/-- The successful wake count fits even a signed 32-bit integer and is returned exactly. -/
theorem wake_result {a : Addr} {n k : Nat} (h : Step mode key m w t d v (.wake t a n k) w') :
    k ≤ n ∧ n < 2^31 ∧ v = some (BitVec.ofNat 64 k) ∧ (BitVec.ofNat 64 k).toInt = k :=
  Proofs.wake_result h

variable {nr : Nat} {xs : List Reg} {req : Request} {ret : Reg}

/-- Immediate returns replay as a single event. -/
theorem completed_immediate (hd : decode mode nr xs = some req)
    (h : Step mode key m w t (.sys nr xs) (some ret) e w') :
    Completed t req [e] ret :=
  Proofs.completed_immediate hd h

/-- A parked call replays as two local events. Other threads can change the shared
state between them. The finish must be for the same thread and address. -/
theorem completed_resume {why : Futex.Cause} (hd : decode mode nr xs = some req)
    (park : Step mode key m w t (.sys nr xs) none e w')
    (finish : Step mode key m' u t .resume (some ret) (.resume t req.addr why) u') :
    Completed t req [e, .resume t req.addr why] ret :=
  Proofs.completed_resume hd park finish

end

open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width w32 w64 word)

theorem invoke_typed (op : Op) :
    (invoke op).HasType [Ty.base w64, .base w32] (.base w64) :=
  .op (.pair (.var rfl) (.var rfl))

theorem operand_words (mode : Mode) (op : Op) (p : Reg) (v : Futex.Word) :
    operand mode op (.pair (word (w := w64) p) (word (w := w32) v)) =
      decode mode nrFutex (args mode op p (v.setWidth 64)) := by
  rfl

/-- Local LambdaSSA evaluation consumes exactly the completed fragment and binds the return. -/
theorem eval_iff (env : Env Atom) (op : Op) (es tail : List (Futex.Event T)) (v : Val) :
    Tm.Eval (instr mode t) env (invoke op) es v tail ↔
      instr mode t op (.pair (env 0) (env 1)) es v tail :=
  Proofs.eval_iff env op es tail v

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI
