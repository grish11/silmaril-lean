module

public import Silmaril.Semantics.While.Atomic.Defs

/-! # Atomic evaluation and renaming

Reads commute with arbitrary renamings. For writes, injectivity rules
out aliases of the target. Extension effects have their own hypothesis. -/

public section

namespace Silmaril.Semantics.While.Atomic

universe u u' v w w'

variable {ι : Type u} {ι' : Type u'} {V : Type v} {X : Type w} {X' : Type w'}

@[simp] theorem value_map (f : ι → ι') (e : VExpr ι V) (s : Store ι' V) :
    value (e.map f) s = value e (s ∘ f) := by
  induction e <;> simp [VExpr.map, value, *]

@[simp] theorem test_map (f : ι → ι') (b : BExpr ι V) (s : Store ι' V) :
    test (b.map f) s = test b (s ∘ f) := by
  induction b <;> simp [BExpr.map, test, *]

@[simp] theorem guard_map (f : ι → ι') (b : BExpr ι V) (s : Store ι' V) :
    guard (b.map f) s = guard b (s ∘ f) := by
  simp [guard]

@[simp] theorem guard_left_iff (b : BExpr ι V) (s : Store ι V) :
    guard b s = .inl () ↔ test b s = false := by
  cases h : test b s <;> simp [guard, h]

@[simp] theorem guard_right_iff (b : BExpr ι V) (s : Store ι V) :
    guard b s = .inr () ↔ test b s = true := by
  cases h : test b s <;> simp [guard, h]

variable [DecidableEq ι]

@[simp] theorem assign_self (x : ι) (e : VExpr ι V) (s : Store ι V) :
    assign x e s x = value e s := by
  simp [assign]

@[simp] theorem assign_of_ne {x y : ι} (h : y ≠ x) (e : VExpr ι V) (s : Store ι V) :
    assign x e s y = s y := by
  simp [assign, h]

variable [DecidableEq ι'] {f : ι → ι'}

theorem assign_map (hf : Function.Injective f) (x : ι) (e : VExpr ι V) (s : Store ι' V) :
    assign (f x) (e.map f) s ∘ f = assign x e (s ∘ f) := by
  unfold assign
  rw [value_map, Function.update_comp_eq_of_injective s hf]

theorem step_map (hf : Function.Injective f) (h : X → X')
    (extra : X → Store ι V → Store ι V) (extra' : X' → Store ι' V → Store ι' V)
    (comm : ∀ x s, extra' (h x) s ∘ f = extra x (s ∘ f))
    (a : Atom ι V X) (s : Store ι' V) :
    step extra' (a.map f h) s ∘ f = step extra a (s ∘ f) := by
  cases a with
  | assign x e => exact assign_map hf x e s
  | extra x => exact comm x s

end Silmaril.Semantics.While.Atomic
