module

public import Silmaril.Machine.BPF.LoopBridge.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.LoopBridge

open Silmaril.Machine.BPF Silmaril.Machine.BPF.LoopBridge
open ISA ISA.Extended
open Silmaril.Machine.BPF.Extended

variable {σ : Type}

theorem helper_valid : helperProgram.all (wellFormed .linux618 .all) := by decide

theorem callback_exit (i : UInt64) :
    (callbackRun i).reason? = some (.exit (stopAtTwo i).code.toBitVec) := by
  let t := { callbackStart i with pc := 8, regs := (callbackStart i).regs.put 0 1 }
  change (run helperConfig helperProgram noCalls 2
    (if Silmaril.Machine.BPF.Extended.compare .w64 .eq i.toBitVec 2 then
      { t with pc := 9 } else t)).reason? = _
  simp only [Silmaril.Machine.BPF.Extended.compare, bits, BitVec.setWidth_eq, stopAtTwo]
  change (run helperConfig helperProgram noCalls 2
    (if decide (i.toBitVec = 2) then { t with pc := 9 } else t)).reason? = _
  by_cases h : i.toBitVec = 2
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem vmCallback_spec (i : UInt64) (log : List UInt64) :
    vmCallback i log = (stopAtTwo i, i :: log) := by
  unfold vmCallback
  rw [callback_exit]
  cases stopAtTwo i <;> rfl

private theorem returned_put (rs : Registers) (j : Reg) (hj : j.toNat ≤ 5) (x v : Word) :
    (rs.put j x).returned v = rs.returned v := by
  funext k
  by_cases h : k = j
  · subst k
    simp [Registers.returned, hj]
  · simp [Registers.returned, Registers.put, h]

theorem helper_bytes (w : World σ) (n : Word) (f : Loops.Body UInt64 σ) :
    let s := initial w n
    let r := Loops.bpfLoop (UInt32.ofNat n.toNat) 0 f w.shared
    execute helperConfig .linux618 helperProgram (loopDriver f) 5 s =
      .stop (.exit (BitVec.ofInt 64 r.rc)) (helperEnd s r) := by
  dsimp only
  rw [execute, runBytes_encode helper_valid]
  let s := initial w n
  let r := Loops.bpfLoop (UInt32.ofNat n.toNat) 0 f w.shared
  let v := BitVec.ofInt 64 r.rc
  change RunResult.stop (.exit v)
    { helperEnd s r with regs := (((s.regs.put 2 callbackToken).put 3 0).put 4 0).returned v } = _
  rw [returned_put _ 4 (by decide), returned_put _ 3 (by decide), returned_put _ 2 (by decide)]
  rfl

private theorem chosen_step {cfg : Config} {p : List Concrete} {s : State σ}
    {f : Loops.Body UInt64 σ} {t : StepResult σ}
    (h : Step cfg p (loopEnv f) s t) : step cfg p (loopOracle f) s = t := by
  unfold Step at h
  unfold step
  cases hd : dispatch cfg p s with
  | pure r => simpa [hd, eq_comm] using h
  | call req =>
    simp only [hd] at h
    obtain ⟨reply, rfl, rfl⟩ := h
    rfl

private theorem chosen_run {cfg : Config} {p : List Concrete} {s : State σ}
    {f : Loops.Body UInt64 σ} {fuel : Nat} {t : RunResult σ}
    (h : Run cfg p (loopEnv f) fuel s t) : run cfg p (loopDriver f) fuel s = t := by
  induction h with
  | exhausted => rfl
  | stop edge =>
    rw [run, show loopDriver f 0 = loopOracle f from rfl, chosen_step edge]
  | next edge rest ih =>
    rw [run, show loopDriver f 0 = loopOracle f from rfl, chosen_step edge]
    exact ih

theorem helper_contract (w : World σ) (n : Word) (f : Loops.Body UInt64 σ) (t : RunResult σ) :
    let s := initial w n
    let r := Loops.bpfLoop (UInt32.ofNat n.toNat) 0 f w.shared
    RunBytes helperConfig .linux618 .all (toBytes helperConfig.host helperProgram)
      (loopEnv f) 5 s t ↔ t = .stop (.exit (BitVec.ofInt 64 r.rc)) (helperEnd s r) := by
  dsimp only
  have eq := helper_bytes w n f
  simp only [execute, runBytes_encode helper_valid] at eq
  rw [RunBytes_encode helper_valid, ← eq]
  constructor
  · intro h
    exact (chosen_run h).symm
  · intro h
    rw [h]
    exact run_sound _ (follows_of_allowed _ (fun _ _ => rfl))

end Silmaril.Proofs.Machine.BPF.LoopBridge
