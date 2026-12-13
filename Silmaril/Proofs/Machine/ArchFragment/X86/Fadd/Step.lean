module

public import Silmaril.Machine.ArchFragment.X86.Fadd.Defs
public import Silmaril.X86.Features.Ext.X87.Lattice
public import Silmaril.Numeric.Ieee754.Std.Isa
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Standard
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Arithmetic
import Silmaril.Machine.ArchFragment.X86.X87State.Stack.Thms

/-! # Fetched D8 C0+i, the x87 cell frame, and status after delivery -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.Fadd

open Silmaril.Machine Silmaril.Machine.ArchFragment Silmaril.Machine.ArchFragment.X86.Fadd
open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.Numeric.Ieee754.Std (Isa)
open Silmaril.X86 (Word fetchWindow maxInstrLength fetchBytes_prefix_fetchWindow)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

theorem sem_eq (i : Fin 8) (s : State) :
    fragment.sem i s = X87State.install s <$>
      (X87State.PureOp.arithSt0 .add i).eval (X87State.project s.x87) := by
  let f := X86.fields.comp (RegisterFrame.subset X86.schema.Val fun k => (k == .x87) = true)
  let o := (X87State.PureOp.arithSt0 .add i).eval (X87State.project s.x87)
  rw [Arch.sem_apply]
  change f.put s <$> ((fun t => Function.update (f.get s) ⟨.x87, rfl⟩ (X87State.rebuild t)) <$> o) =
    X87State.install s <$> o
  erw [← comp_map]
  refine congrArg (fun g => g <$> o) (funext fun t => ?_)
  erw [Function.comp_apply, comp_subset_put_update X86.fields (fun k => k == .x87),
    RegisterFrame.put_get]
  rfl

private theorem pure_sum (i : Fin 8) (x : X87) (h : Domain i x) :
    (X87State.PureOp.arithSt0 .add i).eval (X87State.project x) =
      .ok (X87State.project (deliver x (sum (.ofBits (x.st 0)) (.ofBits (x.st i)) (rc x)))) := by
  obtain ⟨hp, h0, hi, hc, hab⟩ := h
  have hv := addVals_eq hab (rc x)
  simp only [X87Extended80.toBits_ofBits] at hv
  simp only [X87State.PureOp.eval, X87State.rebuild_project, hp, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, X87State.arithLocal, hc, h0, hi, Bool.false_or, Fpu.Arith.eval, hv,
    X87State.finishLocal]
  simp [sum, Fpu.Extended80.Result.toPacked, Fpu.effective, Fpu.dispose, deliver]

theorem stdMode_ofBits : ∀ b : BitVec 2,
    stdMode (Fpu.RC.ofBits b) = Numeric.Float.x86RoundingControl b := by decide +kernel

private theorem encode_fadd :
    ∀ i : Fin 8, Fpu.encode (.arithSt0 .add i) = [0xD8, 0xC0 + BitVec.ofNat 8 i.val] := by
  decide +kernel

theorem step_sum (i : Fin 8) {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD8, 0xC0 + BitVec.ofNat 8 i.val])
    (hx : F.has .x87 = true) (h : Domain i m.state.x87) :
    let x := m.state.x87
    let r := sum (.ofBits (x.st 0)) (.ofBits (x.st i)) (rc x)
    let y := deliver x r
    let sw := x.status ||| (if r.exc.pe then 0x20 else 0)
    Silmaril.X86.Features.step F exts exit m = .retired ⟨(m.state.setX87 y).advance 2, m.memory⟩ ∧
      fragment.sem i m.state = .ok (m.state.setX87 y) ∧
      (X87State.PureOp.arithSt0 .add i).eval (X87State.project x) = .ok (X87State.project y) ∧
      Isa.x87.add (Numeric.Ieee754.Std.X87.encoding .hardware)
        (Numeric.Float.x86RoundingControl x.roundingControl)
        (X87Extended80.ofBits (x.st 0)).fields (X87Extended80.ofBits (x.st i)).fields =
        ((X87Extended80.ofBits (y.st 0)).fields, { inexact := r.exc.pe }) ∧
      y.st 0 = r.value.toBits ∧ physTag y (y.phys 0) = 0 ∧
      y.top = x.top ∧ y.control = x.control ∧
      y.status = Fpu.setBit16 (if (sw &&& ~~~x.control &&& 0x3F) != 0
        then sw ||| 0x8080 else sw) 9 r.c1 ∧
      ∀ p, p ≠ x.phys 0 → y.regs p = x.regs p ∧ physTag y p = physTag x p := by
  intro x r y sw
  have hbits : r.exc.bits = if r.exc.pe then 0x20 else 0 := by
    simp [r, sum, Fpu.Exc.bits]
  have hsw : y.status = Fpu.setBit16 (if (sw &&& ~~~x.control &&& 0x3F) != 0
      then sw ||| 0x8080 else sw) 9 r.c1 := by
    simp only [y, deliver, setC1, setC, setStatus, raise, writeSt, setPhysTag, hbits, sw]
  have ht : y.top = x.top := by
    unfold X87.top
    rw [hsw]
    unfold Fpu.setBit16 sw
    split_ifs <;> simp [BitVec.extractLsb'_and, BitVec.extractLsb'_or] <;>
      exact BitVec.and_allOnes
  have hphys : y.phys 0 = x.phys 0 := by simp only [X87.phys, ht]
  have hregs (p : Fin 8) : y.regs p = if p = x.phys 0 then r.value.toBits else x.regs p := rfl
  have htag (p : Fin 8) : physTag y p = if p = x.phys 0 then 0 else physTag x p := by
    have hv : Fpu.tagOf r.value.toBits = 0 := sum_tag h.2.2.2.2 (rc x)
    change physTag (writeSt x 0 r.value.toBits) p = _
    simpa only [X87State.rebuild_writeSt, X87State.State.phys, X87State.rebuild_project, hv] using
      X87State.write_tag (X87State.project x) 0 p r.value
  have hv : y.st 0 = r.value.toBits := by simp [X87.st, hphys, hregs]
  have ho : (X87State.PureOp.arithSt0 .add i).eval (X87State.project m.state.x87) =
      .ok (X87State.project y) := pure_sum i x h
  refine ⟨?_, ?_, ho, ?_, hv, by simp [hphys, htag], ht, rfl, hsw, ?_⟩
  · obtain ⟨more, hw⟩ := fetchBytes_prefix_fetchWindow hf (limit := maxInstrLength) (by decide)
    have hdec : Fpu.decode (fetchWindow m.memory maxInstrLength m.state.core.rip.toNat) =
        some (.arithSt0 .add i, 2) := by
      rw [← hw, ← encode_fadd, Fpu.decode_encode_append, encode_fadd]
      rfl
    rw [Fpu.step_ext hd he hdec (Process.Memory.readWith_permitted hf)]
    unfold extStep
    rw [show Fpu.ext.requires (.arithSt0 .add i) = [.x87] from rfl]
    simp only [FeatureSet.missing, hx, ↓reduceIte]
    have hexec := X87State.pure_exec m.state 2 m.memory (.arithSt0 .add i)
    simp only [ho, X87State.PureOp.instr, X87State.commit, X87State.install,
      X87State.rebuild_project] at hexec
    rw [Fpu.ext_exec, ← hexec]
  · rw [sem_eq, ho]
    change Except.ok (X87State.install m.state (X87State.project y)) = _
    rw [X87State.install, X87State.rebuild_project]
  · rw [hv, X87Extended80.ofBits_toBits, ← stdMode_ofBits]
    exact sum_std h.2.2.2.2 (rc x)
  · intro p hp
    simp [hregs, htag, hp]

end Silmaril.Proofs.Machine.ArchFragment.X86.Fadd
