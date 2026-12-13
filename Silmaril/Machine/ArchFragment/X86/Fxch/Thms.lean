module

public import Silmaril.Machine.ArchFragment.X86.Thms
public import Silmaril.X86.Features.Ext.X87.Lattice
import Silmaril.Proofs.Machine.ArchFragment.X86.Fxch

/-! # FXCH ST(i) at the feature machine's RIP -/

public section

namespace Silmaril.Machine.ArchFragment.X86.Fxch

open Silmaril.X86 (Word)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

/-- Two executable bytes suffice. The feature check precedes the framed register step.
This includes the local model's pending fault and its two stack-underflow responses. -/
theorem step_eq (i : Fin 8) {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xC8 + BitVec.ofNat 8 i.val]) :
    Silmaril.X86.Features.step F exts exit m =
      if F.has .x87 then
        match arch.sem (.fxch i) m.state with
        | .ok t => .retired ⟨t.advance 2, m.memory⟩
        | .error f => .fault f
      else .featureUD .x87 :=
  Proofs.Machine.ArchFragment.X86.Fxch.step_eq i hd he hf

/-- With ES clear and both tags nonempty, exchange the full images and classify both
written tags, even when i = 0. Clear C1. A pre-existing unmasked flag sets ES and B.
No consistency of tags with images or restriction on the control word is required. -/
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
      ∀ p, p ≠ x.phys 0 → p ≠ x.phys i → y.regs p = x.regs p ∧ physTag y p = physTag x p :=
  Proofs.Machine.ArchFragment.X86.Fxch.step_swap i hd he hf hx hp h0 hi

end Silmaril.Machine.ArchFragment.X86.Fxch
