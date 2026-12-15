module

public import Silmaril.Machine.SQLiteSIMD.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
import Silmaril.Proofs.Machine.SQLiteSIMD.Legacy
import Silmaril.Proofs.Machine.SQLiteSIMD.Wide
import Silmaril.Proofs.Machine.SQLiteSIMD.Sound

/-! Rewrites for the executable SQLite dialect. Equalities of results include
the entire machine state on retirement and the specific stop on failure. -/

public section
namespace Silmaril.Machine.SQLiteSIMD
open MachineIR
open Silmaril.X86 hiding State fetch
open Silmaril.X86.Features hiding State Result

theorem simd_sound (i : Sse9.Instr) (n : Nat) (s : State) :
    (Source.simd i).exec n s = (Summary.mk n (simd i)).eval s :=
  Proofs.Machine.SQLiteSIMD.simd_sound i n s

theorem sse2_sound {i : Sse2.Instr} {e : Effect} (h : sse2 i = some e) (n : Nat) (s : State) :
    (Source.sse2 i).exec n s = (Summary.mk n e).eval s :=
  Proofs.Machine.SQLiteSIMD.sse2_sound h n s

theorem packed_sound {i : SsePacked.Instr} {e : Effect} (h : packed i = some e) (n : Nat) (s : State) :
    (Source.packed i).exec n s = (Summary.mk n e).eval s :=
  Proofs.Machine.SQLiteSIMD.packed_sound h n s

theorem summarize_sound {op : Op} {q : Summary} (h : summarize op = some q) (s : State) :
    op.eval s = q.eval s :=
  Proofs.Machine.SQLiteSIMD.summarize_sound h s

/-- Produce the summary and its proof without choosing or executing an input state. -/
@[expose] def certify (op : Op) : Option { q : Summary // ∀ s, op.eval s = q.eval s } :=
  match h : summarize op with
  | none => none
  | some q => some ⟨q, summarize_sound h⟩

theorem fromBytes_sound {bytes : List Byte} {q : Summary} (h : fromBytes bytes = some q) :
    ∃ op, validate bytes op = true ∧ ∀ s, op.eval s = q.eval s :=
  Proofs.Machine.SQLiteSIMD.fromBytes_sound h

/-- The premise expected by MachineIR.Rewrite.select_sound for any backend list. -/
theorem backend_sound (op : Op) (f : State → Result) (h : backend op = some f) : f = op.eval := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact funext fun s => (summarize_sound hq s).symm

/-- Includes all refusals and stops, even when a store changes executable memory. -/
theorem step_eq (table : Table) : Rewrite.step [backend] table = checkedStep (lookup table) :=
  Rewrite.step_eq [backend] (by simpa using backend_sound) table

/-- The bounded lambda-SSA export with the SIMD interpreter installed. -/
theorem program_iff (table : Table) (k : Nat) (env : Isotope.LambdaSSA.Semantics.Env SSA.Datum)
    (s : State) (h : env 0 = .atom (.state s)) (v : Isotope.Value SSA.Datum) :
    Isotope.LambdaSSA.Semantics.Tm.Eval SSA.instr env (SSA.program table k) () v () ↔
      v = SSA.result (run (Rewrite.step [backend] table) k s) := by
  rw [step_eq]
  exact SSA.program_iff table k env s h v

/-- A summary never bypasses the current fetch or the row validator. -/
theorem checkedStep_summary {code : Code} {row : Row} {q : Summary} {s : State}
    (entry : code s.cpu.core.rip = some row) (h : summarize row.op = some q) :
    checkedStep code s = (fetch s).bind fun (_, bytes) =>
      if row.bytes ≠ bytes then .error .changed
      else if validate bytes row.op then .ok (q.eval s)
      else .error .invalid :=
  Proofs.Machine.SQLiteSIMD.checkedStep_summary entry h

/-- Peel one validated instruction. The suffix can contain any MachineIR operation. -/
theorem run_summary {code : Code} {row : Row} {q : Summary} {s : State} {i : Source}
    (entry : code s.cpu.core.rip = some row) (loaded : fetch s = .ok (i, row.bytes))
    (valid : validate row.bytes row.op = true) (h : fromBytes row.bytes = some q) (k : Nat) :
    run (checkedStep code) (k + 1) s =
      match q.eval s with
      | .error fault => .ok (.error fault)
      | .ok t => run (checkedStep code) k t :=
  Proofs.Machine.SQLiteSIMD.run_summary entry loaded valid h k

theorem retirement_frame {op : Op} {q : Summary} {s t : State}
    (h : summarize op = some q) (retired : op.eval s = .ok t) :
    t.cpu.core.rip = next s q.length ∧ t.cpu.core.flags = s.cpu.core.flags ∧
    t.cpu.core.fsBase = s.cpu.core.fsBase ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.SQLiteSIMD.retirement_frame h retired

@[simp] theorem eval_vector_reg (d r : XReg) (f : Combine) (n : Nat) (s : State) :
    (Summary.mk n (.vector d f (.reg r))).eval s =
      .ok ((Write.xmm d (f.eval (s.cpu.xmm d) (s.cpu.xmm r))).commit s n) := rfl

theorem eval_vector_fault {arg : Input} {s : State} {n : Nat} {fault : Stop}
    (h : arg.read s n = .error fault) (d : XReg) (f : Combine) :
    (Summary.mk n (.vector d f arg)).eval s = .error fault := by
  simp only [Summary.eval, Effect.compute, h]
  rfl

@[simp] theorem commit_xmm (d r : XReg) (v : BitVec 128) (s : State) (n : Nat) :
    ((Write.xmm d v).commit s n).cpu.xmm r = if r = d then v else s.cpu.xmm r := rfl

end Silmaril.Machine.SQLiteSIMD
