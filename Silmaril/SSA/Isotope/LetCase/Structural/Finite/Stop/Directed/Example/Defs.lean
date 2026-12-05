module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Example.Defs

/-! # Two branching programs of two requests each

With `lo, hi : unit → unit + unit` and no other primitives, in the empty
context:
- `left := let x = lo() in case x of inl _ => lo() | inr _ => hi()`;
- `right := let x = hi() in case x of inl _ => hi() | inr _ => hi()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Ordered.Directed (DirSig)

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
abbrev Sig := DirSig PEmpty U C2

/-- `let x = lo() in case x of inl _ => lo() | inr _ => hi()`. -/
def dLeft : Derivation Sig Γ₀ .nil
    (.let₁ (.op .lo (Symbol.unit (Δ := (.nil : BoundCtx (Ty Empty) 0))).term)
      (.case (.bv 0) (.op .lo .unit) (.op .hi .unit))) C2 :=
  .let₁ (.op (f := DirSig.lo) (Symbol.unit (Δ := .nil)).derivation)
    (.case (.bv (ι := 0)) (.op (f := DirSig.lo) .unit) (.op (f := DirSig.hi) .unit))

/-- `let x = hi() in case x of inl _ => hi() | inr _ => hi()`. -/
def dRight : Derivation Sig Γ₀ .nil
    (.let₁ (.op .hi (Symbol.unit (Δ := (.nil : BoundCtx (Ty Empty) 0))).term)
      (.case (.bv 0) (.op .hi .unit) (.op .hi .unit))) C2 :=
  .let₁ (.op (f := DirSig.hi) (Symbol.unit (Δ := .nil)).derivation)
    (.case (.bv (ι := 0)) (.op (f := DirSig.hi) .unit) (.op (f := DirSig.hi) .unit))

theorem atomic_nil : Atomic (.nil : BoundCtx (Ty Empty) 0) := fun i => i.elim0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample
