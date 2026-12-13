module

public import Silmaril.Machine.ArchFragment.X86.Fadd.Defs
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
public import Silmaril.Numeric.Ieee754.Std.Isa
public import Silmaril.X86.Features.Ext.X87.Lattice
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Arithmetic
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Standard
import Silmaril.Proofs.Machine.ArchFragment.X86.Fadd.Step

/-! # Fetched FADD ST(0), ST(i) at full precision in all four rounding modes -/

public section

namespace Silmaril.Machine.ArchFragment.X86.Fadd

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.Numeric.Ieee754.Std (Isa)
open Silmaril.X86 (Word)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

/-- The two rounding-control decoders agree on all four bit patterns. -/
theorem stdMode_ofBits (b : BitVec 2) :
    stdMode (Fpu.RC.ofBits b) = Numeric.Float.x86RoundingControl b :=
  Proofs.Machine.ArchFragment.X86.Fadd.stdMode_ofBits b

/-- The local addition produces all predicted bits, conditions, C1 and tininess. -/
theorem addVals_eq {a b : X87Extended80} (h : Operands a b) (mode : Fpu.RC := .nearest) :
    Fpu.addVals 64 mode a.toBits b.toBits false = (sum a b mode).toPacked :=
  Proofs.Machine.ArchFragment.X86.Fadd.addVals_eq h mode

/-- The separate rational x87 profile produces the same full fields and IEEE flags.
Its only possible flag is inexact, the new PE condition in the local executor. -/
theorem sum_std {a b : X87Extended80} (h : Operands a b) (mode : Fpu.RC := .nearest) :
    Isa.x87.add (Numeric.Ieee754.Std.X87.encoding .hardware) (stdMode mode) a.fields b.fields =
      ((sum a b mode).value.fields, { inexact := (sum a b mode).exc.pe }) :=
  Proofs.Machine.ArchFragment.X86.Fadd.sum_std h mode

/-- In the input binade's units the delivered magnitude is twice its significand.
New PE reports a change in magnitude and C1 reports a strict increase. -/
theorem sum_flags {a b : X87Extended80} (h : Operands a b) (mode : Fpu.RC) :
    let n := a.significand.toNat + b.significand.toNat
    let r := sum a b mode
    (r.exc.pe = true ↔ r.value.significand.toNat * 2 ≠ n) ∧
    (r.c1 = true ↔ r.value.significand.toNat * 2 > n) :=
  Proofs.Machine.ArchFragment.X86.Fadd.sum_flags h mode

/-- Framing installs the state-local result, preserving fault and unmodeled outcomes. -/
theorem sem_eq (i : Fin 8) (s : State) :
    fragment.sem i s = X87State.install s <$>
      (X87State.PureOp.arithSt0 .add i).eval (X87State.project s.x87) :=
  Proofs.Machine.ArchFragment.X86.Fadd.sem_eq i s

/-- One retirement at RIP. Only ST(0) is written and retagged. PE is sticky. C1 reports
increased magnitude. Any unmasked sticky exception sets ES and B. The entire remaining
state and memory are framed, apart from the two-byte advance. -/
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
      ∀ p, p ≠ x.phys 0 → y.regs p = x.regs p ∧ physTag y p = physTag x p :=
  Proofs.Machine.ArchFragment.X86.Fadd.step_sum i hd he hf hx h

end Silmaril.Machine.ArchFragment.X86.Fadd
