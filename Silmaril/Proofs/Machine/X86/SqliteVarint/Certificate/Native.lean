module

public import Silmaril.Machine.X86.SqliteVarint.Short.Thms
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Length
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Codec

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate

open Silmaril.X86 Silmaril.X86.SqliteVarint Silmaril.X86.SqliteVarint.Certificate
open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

variable {image : List Byte} {ls : List Varint.Instr} {rs : List Rule}

theorem length_sound (ok : Length.check image ls rs = true) (x : UInt64)
    (s : Silmaril.X86.State) (m : Memory) (link : Word)
    (entry : s.rip = 0) (arg : s.read .rdi = x.toBitVec) (sp : s.read .rsp = 8)
    (hl : Linked m link) :
    ∃ fs t, run image link 32 ⟨s, m⟩ = some (fs, t) ∧
      accesses fs = [⟨.load, 8, 8, false⟩] ∧
      t.core.rip = link ∧ t.core.read .rsp = 16 ∧ t.memory = m ∧
      eax t.core = measured x ∧
      VexGhidra.runGhidraLength ls 32 x m = .ok (eax t.core, t.memory) := by
  simp only [Length.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.1]
  obtain ⟨fs, t, a, b, c, d, e, f, g, _⟩ := length_agrees x s m link entry arg sp hl
  refine ⟨fs, t, a, b, c, d, e, f, ?_⟩
  unfold VexGhidra.runGhidraLength
  rw [Length.execution ok.2]
  exact g

variable {ci : List Byte} {cs : List Codec.Instr} {cr : List Rule}
  {s : Codec.State} {x : UInt64} {m : Memory}

private theorem invoke (hc : CodecIR.check ci cs cr = true)
    (e : Codec.Entry) (l : Codec.Layout) (x : UInt64) (s : Codec.State) (fuel : Nat) :
    Codec.invoke cs e l x s fuel = Codec.invokeChecked Codec.code e l x s fuel := by
  rw [Codec.invokeChecked_code]
  unfold Codec.invoke
  rw [CodecIR.execution (Bool.and_eq_true_iff.mp hc).2]

private theorem put (hc : CodecIR.check ci cs cr = true) (h : Ready (.put x) s) :
    Codec.invoke cs .put layout x s 16 = Short.callSpec (.put x) s layout := by
  rw [invoke hc]
  exact Short.checked_put x s layout (admitted (p := .call (.put x)) h).1 16 (by decide)

private theorem get (hc : CodecIR.check ci cs cr = true) (h : Ready .get s) :
    Codec.invoke cs .get layout 0 s 16 = Short.callSpec .get s layout := by
  rw [invoke hc]
  exact Short.checked_get s layout (admitted (p := .call .get) h).1 16 (by decide)

theorem put_sound (hc : CodecIR.check ci cs cr = true) (h : Ready (.put x) s) (rep : Represents s m) :
    ci = codecImage ∧ ∃ n t u, Reports (.put x) s m n t u ∧
      Codec.invoke cs .put layout x s 16 = .ok (n, t) := by
  obtain ⟨n, t, u, hr, hs, _⟩ := execution h rep
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1, n, t, u, hr, (put hc h).trans hs⟩

theorem get_sound (hc : CodecIR.check ci cs cr = true) (h : Ready .get s) (rep : Represents s m) :
    ci = codecImage ∧ ∃ n t u, Reports .get s m n t u ∧
      Codec.invoke cs .get layout 0 s 16 = .ok (n, t) := by
  obtain ⟨n, t, u, hr, hs, _⟩ := execution h rep
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1, n, t, u, hr, (get hc h).trans hs⟩

open Monotonicity VexGhidra

theorem equivalent (hl : Length.check image ls rs = true) (hc : CodecIR.check ci cs cr = true) :
    Equivalent (runs (ghidraBridgeMachine ls cs 32 16)) := by
  apply lift_calls
  intro c s h y
  have ha : c.allowed s layout := (admitted (p := .call c) h).1
  obtain ⟨m, rep⟩ := representable h.1 h.2.1
  obtain ⟨n, t, u, _, hs, _⟩ := execution h rep
  rw [call_spec h, hs]
  simp only [ghidraBridgeMachine, ha, true_and]
  cases c with
  | length x =>
    have hx : runGhidraLength ls 32 x s = .ok (measured x, s) := by
      unfold runGhidraLength
      rw [Length.execution (Bool.and_eq_true_iff.mp hl).2]
      exact length_eq x s
    simp [hx, ← hs, Short.callSpec]
  | put x => simp [put hc h, hs]
  | get => simp [get hc h, hs]

variable {lv cv : List Vex.Raw.Block} {lg : List LengthBlockPacket} {cg : List CodecBlockPacket}

theorem converted (hl : Length.check image ls rs = true) (hc : CodecIR.check ci cs cr = true)
    (l₁ : ghidraLengthToVex ls = .ok lv) (c₁ : ghidraCodecToVex cs = .ok cv)
    (l₂ : vexToGhidraLengthPackets lv = .ok lg) (c₂ : vexToGhidraCodecPackets cv = .ok cg) :
    Equivalent (runs (vexBridgeMachine lv cv 32 16)) ∧
      Equivalent (runs (ghidraBridgeMachine (lengthPacketsToInstrs lg) (codecPacketsToInstrs cg) 33 17)) := by
  have step (c : Short.Call) (s : Codec.State) (h : Ready c s) (y : Reply) :
      (vexBridgeMachine lv cv 32 16 c s layout y ↔ native c s layout y) ∧
      (ghidraBridgeMachine (lengthPacketsToInstrs lg) (codecPacketsToInstrs cg) 33 17 c s layout y ↔
        native c s layout y) := by
    have ha := (admitted (p := .call c) h).1
    change c.allowed s layout at ha
    obtain ⟨m, rep⟩ := representable h.1 h.2.1
    obtain ⟨n, t, u, _, hs, _⟩ := execution h rep
    rw [call_spec h, hs]
    simp only [vexBridgeMachine, ghidraBridgeMachine, ha, true_and]
    cases c with
    | length x =>
      have seen : Vex.runLength lv 32 x s = .ok (measured x, s) := by
        apply (length_ghidraToVex_checked_iff l₁).mpr
        rw [Length.execution (Bool.and_eq_true_iff.mp hl).2]
        have he := length_eq x s
        unfold runLength at he
        cases hr : Varint.execute Varint.code 32 0 {rdi := x.toNat} with
        | error => simp [budget, hr, bind, Except.bind] at he
        | ok r =>
          refine ⟨r, rfl, ?_⟩
          simpa [budget, hr, bind, Except.bind, pure, Except.pure] using he
      have back := length_vexToGhidra_checked_preserves_ok l₂ (fuelG := 33) (by decide) seen
      simp [seen, back, ← hs, Short.callSpec]
    | put x =>
      have seen := (codec_ghidraToVex_checked_iff c₁).mpr ((put hc h).trans hs)
      have back := codec_vexToGhidra_checked_preserves_ok c₂ .put layout x s t 16 17 (by decide) n seen
      simp [seen, back]
    | get =>
      have seen := (codec_ghidraToVex_checked_iff c₁).mpr ((get hc h).trans hs)
      have back := codec_vexToGhidra_checked_preserves_ok c₂ .get layout 0 s t 16 17 (by decide) n seen
      simp [seen, back]
  exact ⟨lift_calls _ (fun c s h y => (step c s h y).1),
    lift_calls _ (fun c s h y => (step c s h y).2)⟩

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate
