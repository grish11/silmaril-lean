module

public import Silmaril.Machine.ArchFragment.X86.Thms
public import Silmaril.X86.Features.Ext.X87.Lattice
import Silmaril.Machine.ArchFragment.X86.X87State.Stack.Thms

/-! # FXCH dispatch and the two TOP-relative writes -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.Fxch

open Silmaril.Machine.ArchFragment Silmaril.Machine.ArchFragment.X86
open Silmaril.X86 (Word fetchWindow maxInstrLength fetchBytes_prefix_fetchWindow)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

private theorem encode_fxch :
    ∀ i : Fin 8, Fpu.encode (.fxch i) = [0xD9, 0xC8 + BitVec.ofNat 8 i.val] := by decide +kernel

theorem step_eq (i : Fin 8) {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xC8 + BitVec.ofNat 8 i.val]) :
    Silmaril.X86.Features.step F exts exit m =
      if F.has .x87 then
        match arch.sem (.fxch i) m.state with
        | .ok t => .retired ⟨t.advance 2, m.memory⟩
        | .error f => .fault f
      else .featureUD .x87 := by
  obtain ⟨more, hw⟩ := fetchBytes_prefix_fetchWindow hf (limit := maxInstrLength) (by decide)
  have hdec : Fpu.decode (fetchWindow m.memory maxInstrLength m.state.core.rip.toNat) =
      some (.fxch i, 2) := by
    rw [← hw, ← encode_fxch, Fpu.decode_encode_append, encode_fxch]
    rfl
  rw [Fpu.step_ext hd he hdec (Process.Memory.readWith_permitted hf)]
  unfold extStep
  rw [show Fpu.ext.requires (.fxch i) = [.x87] from rfl]
  by_cases hx : F.has .x87
  · simp only [FeatureSet.missing, hx, ↓reduceIte]
    rw [Fpu.ext_exec, fxch_exec]
    cases arch.sem (.fxch i) m.state <;> rfl
  · simp [FeatureSet.missing, hx]

private theorem write_tag (x : X87) (i p : Fin 8) (v : BitVec 80) :
    physTag (writeSt x i v) p = if p = x.phys i then Fpu.tagOf v else physTag x p := by
  simpa only [X87State.rebuild_writeSt, X87State.State.phys, X87State.rebuild_project,
    Numeric.Ieee754.X87Extended80.toBits_ofBits] using
    X87State.write_tag (X87State.project x) i p (.ofBits v)

theorem step_swap (i : Fin 8) {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xC8 + BitVec.ofNat 8 i.val])
    (hx : F.has .x87 = true) (hp : pendingMF m.state.x87 = false)
    (h0 : empty m.state.x87 0 = false) (hi : empty m.state.x87 i = false) :
    let x := m.state.x87
    let y := setC1 (raise (writeSt (writeSt x 0 (x.st i)) i (x.st 0)) {}) false
    Silmaril.X86.Features.step F exts exit m = .retired ⟨(m.state.setX87 y).advance 2, m.memory⟩ ∧
      arch.sem (.fxch i) m.state = .ok (m.state.setX87 y) ∧
      y.top = x.top ∧ y.control = x.control ∧
      y.status = (if (x.status &&& ~~~x.control &&& 0x3F) != 0
        then x.status ||| 0x8080 else x.status) &&& 0xFDFF ∧
      y.st 0 = x.st i ∧ y.st i = x.st 0 ∧
      physTag y (y.phys 0) = Fpu.tagOf (x.st i) ∧ physTag y (y.phys i) = Fpu.tagOf (x.st 0) ∧
      ∀ p, p ≠ x.phys 0 → p ≠ x.phys i → y.regs p = x.regs p ∧ physTag y p = physTag x p := by
  intro x y
  have hs : arch.sem (.fxch i) m.state = .ok (m.state.setX87 y) := by
    rw [fxch_sem]
    simp [fxchX87, hp, h0, hi, preHolds, y, x]
  have hsw : y.status = (if (x.status &&& ~~~x.control &&& 0x3F) != 0
      then x.status ||| 0x8080 else x.status) &&& 0xFDFF := by
    simp only [y, setC1, setC, setStatus, Fpu.setBit16, Bool.false_eq_true, ↓reduceIte,
      raise, writeSt, setPhysTag, show ({} : Fpu.Exc).bits = 0#16 from rfl, BitVec.or_zero]
    rfl
  have ht : y.top = x.top := by
    unfold X87.top
    rw [hsw]
    split <;> simp only [BitVec.extractLsb'_and, BitVec.extractLsb'_or,
      show (0xFDFF : BitVec 16).extractLsb' 11 3 = BitVec.allOnes 3 by decide,
      show (0x8080 : BitVec 16).extractLsb' 11 3 = 0#3 by decide, BitVec.or_zero, BitVec.and_allOnes]
  have hphys (j : Fin 8) : y.phys j = x.phys j := by simp only [X87.phys, ht]
  have hr (p : Fin 8) : y.regs p =
      if p = x.phys i then x.st 0 else if p = x.phys 0 then x.st i else x.regs p := rfl
  have htag (p : Fin 8) : physTag y p =
      if p = x.phys i then Fpu.tagOf (x.st 0)
      else if p = x.phys 0 then Fpu.tagOf (x.st i) else physTag x p := by
    change physTag (writeSt (writeSt x 0 (x.st i)) i (x.st 0)) p = _
    rw [write_tag, write_tag]
    rfl
  refine ⟨?_, hs, ht, rfl, hsw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_eq i hd he hf, ite_eq_left hx, hs]
  · by_cases h : x.phys 0 = x.phys i <;> simp [X87.st, hphys, hr, h]
  · simp [X87.st, hphys, hr]
  · by_cases h : x.phys 0 = x.phys i <;> simp [hphys, htag, X87.st, h]
  · simp [hphys, htag]
  · intro p hp0 hpi
    simp [hr, htag, hp0, hpi]

end Silmaril.Proofs.Machine.ArchFragment.X86.Fxch
