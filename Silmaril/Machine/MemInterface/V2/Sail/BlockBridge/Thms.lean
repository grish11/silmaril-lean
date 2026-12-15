module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BlockBridge.Replay
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BlockBridge.Litmus

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockBridge

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {S T : Type}

/-- The adapter recovers the library's instruction relation for any deterministic oracle. -/
theorem call_iff (step : MemStep x86Config S) (op : MemOp x86Config)
    (arg : Val) (s : S) (v : Val) (s' : S) :
    instrMem x86Config x86_addrSize_pos step op arg s v s' ↔
      ∃ c r, Call op arg c r v ∧ step c s = (r, s') :=
  Proofs.call_iff step op arg s v s'

open Silmaril.Sail.BitVec (word w64)

/-- A successful ordinary load binds the byte in the event. -/
theorem load_iff (t : T) (a : BitVec 64) (es tail : List (XEvent T)) (v : Val) :
    instr t (.load readAcc ()) (word (w := w64) a) es v tail ↔
      ∃ b : Byte, v = word (w := w8) b ∧ es = .load t a.toNat [b] :: tail :=
  Proofs.load_iff t a es tail v

/-- A store observes exactly the byte in its operand pair and returns unit. -/
theorem store_iff (t : T) (a : BitVec 64) (b : Byte) (es tail : List (XEvent T)) (v : Val) :
    instr t (.store writeAcc ()) (.pair (word (w := w64) a) (word (w := w8) b)) es v tail ↔
      v = .unit ∧ es = .store t a.toNat [b] :: tail :=
  Proofs.store_iff t a b es tail v

variable [DecidableEq T]

/-- A global control word is realizable exactly when every lowered LambdaSSA
term can consume its own events and yield the specified value. -/
theorem schedule_iff (q : T → Cursor) (es : List (XEvent T)) (v : T → Val) :
    (∃ q', Visible.Runs program.schedule q es q' ∧ finished q' v) ↔ evaluates q es v :=
  Proofs.schedule_iff q es v

/-- Exact SC adequacy, including the initial and final partial byte heap. -/
theorem sc_iff (q : T → Cursor) (es : List (XEvent T)) (v : T → Val) (m u : Mem) :
    (∃ q', Visible.Runs (program.run Control.sc Control.noEnv) (q, m) es (q', u) ∧
      finished q' v) ↔ evaluates q es v ∧ Execution SCStep m es u := by
  simp only [Visible.sc_iff, ← schedule_iff, @and_right_comm _ _ (finished _ v), exists_and_right]

/-- TSO starts with empty FIFOs. The endpoint may retain pending writes.
Use `xembed u` as endpoint to require drainage. -/
theorem tso_iff (q : T → Cursor) (es : List (XEvent T)) (v : T → Val)
    (m : Mem) (s : XState T) :
    (∃ q', Visible.Runs (program.run Control.tso XFlush) (q, xembed m) es (q', s) ∧
      finished q' v) ↔ evaluates q es v ∧ Execution XWeakStep (xembed m) es s := by
  simp only [Visible.tso_execution_iff _ _ _ (xembed m) _ _ (.inr fun _ => rfl),
    ← schedule_iff, @and_right_comm _ _ (finished _ v), exists_and_right]

/-- Preserve the word, all returned values and final memory together. -/
theorem sc_to_drained_tso {q : T → Cursor} {es : List (XEvent T)} {v : T → Val} {m u : Mem}
    (h : evaluates q es v ∧ Execution SCStep m es u) :
    evaluates q es v ∧ Execution XWeakStep (xembed m) es (xembed u) := by
  obtain ⟨q', run, done⟩ := (sc_iff ..).mpr h
  exact (tso_iff ..).mp ⟨q', Visible.of_sc run, done⟩

namespace SB

theorem wellTyped :
    block.WellTyped x86Config x86_addrSize_pos [.base w64, .base w64, .base w8] (.base w8) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both SSA threads yield zero and both writes reach shared memory. -/
theorem tso_allowed :
    ∃ q', Visible.Runs (program.run Control.tso XFlush) (start, Litmus.xinitial)
      SB.word (q', xembed finalHeap) ∧ finished q' zeros :=
  (tso_iff ..).mpr ⟨Proofs.sb_evaluates, Proofs.sb_drained⟩

/-- Exclude the return values alone, quantifying over every word and final heap. -/
theorem sc_forbidden :
    ¬ ∃ es u q', Visible.Runs (program.run Control.sc Control.noEnv)
      (start, Litmus.zeroMem) es (q', u) ∧ finished q' zeros := by
  rintro ⟨es, u, h⟩
  exact Proofs.sb_forbidden ((sc_iff ..).mp h)

end SB
end Silmaril.Machine.MemInterface.V2.Sail.BlockBridge
