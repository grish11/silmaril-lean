module

public import Silmaril.Semantics.While.Expressions.Defs

/-! # Structural renaming laws for WHILE expressions and assignments

Injectivity concerns equality of syntax trees. No operator needs to be
injective or have decidable equality.
-/

public section

namespace Silmaril.Semantics.While

universe u u' u'' v w w' w''

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {V : Type v}
variable {X : Type w} {X' : Type w'} {X'' : Type w''}

namespace VExpr

@[simp] theorem map_id (e : VExpr ι V) : e.map id = e := by
  induction e <;> dsimp only [map] <;> congr 1

theorem map_comp (f : ι → ι') (g : ι' → ι'') (e : VExpr ι V) :
    (e.map f).map g = e.map (g ∘ f) := by
  induction e <;> dsimp only [map] <;> congr 1

theorem map_injective {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (map (V := V) f) := by
  intro a b eq
  induction a generalizing b <;> cases b
  all_goals injection eq <;> congr 1 <;> solve_by_elim

end VExpr

namespace BExpr

@[simp] theorem map_id (e : BExpr ι V) : e.map id = e := by
  induction e <;> dsimp only [map] <;> congr 1 <;> apply VExpr.map_id

theorem map_comp (f : ι → ι') (g : ι' → ι'') (e : BExpr ι V) :
    (e.map f).map g = e.map (g ∘ f) := by
  induction e <;> dsimp only [map] <;> congr 1 <;> apply VExpr.map_comp

theorem map_injective {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (map (V := V) f) := by
  intro a b eq
  induction a generalizing b <;> cases b
  all_goals injection eq <;> congr 1 <;> solve_by_elim [VExpr.map_injective hf]

end BExpr

namespace Atom

@[simp] theorem map_id (a : Atom ι V X) : a.map id id = a := by
  cases a <;> dsimp only [map] <;> congr 1 <;> apply VExpr.map_id

theorem map_comp (f : ι → ι') (h : X → X') (g : ι' → ι'') (k : X' → X'')
    (a : Atom ι V X) : (a.map f h).map g k = a.map (g ∘ f) (k ∘ h) := by
  cases a <;> dsimp only [map] <;> congr 1 <;> apply VExpr.map_comp

theorem map_injective {f : ι → ι'} {h : X → X'}
    (hf : Function.Injective f) (hh : Function.Injective h) :
    Function.Injective (map (V := V) f h) := by
  intro a b eq
  cases a <;> cases b
  all_goals injection eq <;> congr 1 <;> solve_by_elim [VExpr.map_injective hf]

end Atom
end Silmaril.Semantics.While
