module

public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Defs

/-! # Non-pop FADD ST(0), ST(i) on a bounded domain

This optional fragment lifts the existing state-local operation into the x86
schema. The independent word prediction applies only on `Domain`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.Fadd

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

/-- Like-signed normals in one binade, with room for the next binade. -/
abbrev Operands (a b : X87Extended80) : Prop :=
  1 ≤ a.exponent ∧ a.exponent ≤ 32765 ∧ b.exponent = a.exponent ∧ b.sign = a.sign ∧
    2 ^ 63 ≤ a.significand.toNat ∧ 2 ^ 63 ≤ b.significand.toNat

/-- The standard direction corresponding to each x87 rounding control. -/
def stdMode : Fpu.RC → Numeric.Ieee754.RoundingMode
  | .nearest => .nearestTiesToEven
  | .down => .towardNegative
  | .up => .towardPositive
  | .zero => .towardZero

/-- Choose the larger magnitude at a halfway sum. Exact sums never increment. -/
def increment (mode : Fpu.RC) (neg : Bool) (n : Nat) : Bool :=
  match mode with
  | .nearest => n % 4 == 3
  | .down => neg && n % 2 == 1
  | .up => !neg && n % 2 == 1
  | .zero => false

/-- Round the 65-bit sum to the significand of the next binade. -/
def roundedHalf (mode : Fpu.RC) (neg : Bool) (n : Nat) : Nat :=
  if increment mode neg n then n / 2 + 1 else n / 2

/-- Divide the 65-bit sum by two, choosing the even neighbor at a tie. -/
abbrev halfEven (n : Nat) : Nat := roundedHalf .nearest false n

/-- Independent word and flag prediction. No call to the ISA addition or rounder. -/
def sum (a b : X87Extended80) (mode : Fpu.RC := .nearest) : Fpu.Extended80.Result :=
  let n := a.significand.toNat + b.significand.toNat
  ⟨.pack a.sign (a.exponent + 1) (roundedHalf mode a.sign n),
    { pe := n % 2 == 1 }, increment mode a.sign n, false⟩

/-- Only incoming state is tested. Exception masks and old sticky flags are unrestricted. -/
abbrev Domain (i : Fin 8) (x : X87) : Prop :=
  pendingMF x = false ∧ empty x 0 = false ∧ empty x i = false ∧
    precision x = some 64 ∧ Operands (.ofBits (x.st 0)) (.ofBits (x.st i))

/-- Deliver the predicted value and status without popping. -/
def deliver (x : X87) (r : Fpu.Extended80.Result) : X87 :=
  setC1 (raise (writeSt x 0 r.value.toBits) r.exc) r.c1

/-- Lift the existing pure operation on the x87 cell, including its stop outcomes. -/
abbrev fragment : Arch (Except X87State.Stop) where
  schema := schema
  State := State
  fields := fields
  Inst := Fin 8
  footprint _ k := k == .x87
  step i l :=
    let x := l ⟨.x87, rfl⟩
    (fun t => Function.update l ⟨.x87, rfl⟩ (X87State.rebuild t)) <$>
      (X87State.PureOp.arithSt0 .add i).eval (X87State.project x)

end Silmaril.Machine.ArchFragment.X86.Fadd
