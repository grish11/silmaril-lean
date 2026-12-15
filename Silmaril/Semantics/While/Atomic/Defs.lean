module

public import Silmaril.Semantics.While.Expressions.Defs
public import Mathlib.Logic.Function.Basic

/-! # Whole-store atomic WHILE leaves

All operands see the same total store. An assignment evaluates and writes
in one transition. A guard observes one store without changing it. This
granularity differs from Kavanagh–Brookes SC, where the individual reads
and the final write may interleave with other threads. -/

@[expose] public section

namespace Silmaril.Semantics.While.Atomic

universe u v w

abbrev Store (ι : Type u) (V : Type v) := ι → V

variable {ι : Type u} {V : Type v} {X : Type w}

def value : VExpr ι V → Store ι V → V
  | .val v, _ => v
  | .var x, s => s x
  | .bin op l r, s => op (value l s) (value r s)

def test : BExpr ι V → Store ι V → Bool
  | .lit b, _ => b
  | .rel op l r, s => op (value l s) (value r s)
  | .not b, s => !(test b s)
  | .conn op l r, s => op (test l s) (test r s)

/-- Left exits a loop, right enters the body. -/
def guard (b : BExpr ι V) (s : Store ι V) : Unit ⊕ Unit :=
  if test b s then .inr () else .inl ()

variable [DecidableEq ι]

def assign (x : ι) (e : VExpr ι V) (s : Store ι V) : Store ι V :=
  Function.update s x (value e s)

/-- The caller interprets each extension as one total atomic store update. -/
def step (extra : X → Store ι V → Store ι V) : Atom ι V X → Store ι V → Store ι V
  | .assign x e => assign x e
  | .extra a => extra a

end Silmaril.Semantics.While.Atomic
