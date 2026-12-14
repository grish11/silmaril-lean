module

public import Silmaril.Semantics.While.Syntax.Defs

/-! # Structural laws for WHILE syntax

The constructor equations of `map`, `fold` and `toPar` hold by reduction.
The laws below require no interpretation of the alphabets.
-/

public section

namespace Silmaril.Semantics.While.Syntax

universe u v u' v' u'' v'' w

variable {A : Type u} {G : Type v} {A' : Type u'} {G' : Type v'}
  {A'' : Type u''} {G'' : Type v''} {R : Type w}

namespace Cmd

@[simp] theorem map_id (c : Cmd A G) : map id id c = c := by
  induction c <;> simp only [map, id_eq, *]

theorem map_comp (f : A → A') (g : G → G') (f' : A' → A'') (g' : G' → G'')
    (c : Cmd A G) : map f' g' (map f g c) = map (f' ∘ f) (g' ∘ g) c := by
  induction c <;> simp only [map, Function.comp_apply, *]

theorem map_injective {f : A → A'} {g : G → G'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  intro c d h
  induction c generalizing d <;> cases d <;> try rfl
  all_goals injection h <;> congr 1 <;> solve_by_elim

/-- Mapping before folding precomposes the leaf and both guard handlers. -/
theorem fold_map (f : A → A') (g : G → G') (s : R) (a : A' → R)
    (q : R → R → R) (i : G' → R → R → R) (l : G' → R → R) (c : Cmd A G) :
    fold s a q i l (map f g c) = fold s (a ∘ f) q (i ∘ g) (l ∘ g) c := by
  induction c <;> simp only [map, fold, Function.comp_apply, *]

theorem toPar_injective : Function.Injective (toPar (A := A) (G := G)) := by
  intro c d h
  induction c generalizing d <;> cases d <;> try rfl
  all_goals injection h <;> congr 1 <;> solve_by_elim

theorem toPar_map (f : A → A') (g : G → G') (c : Cmd A G) :
    toPar (map f g c) = PCmd.map f g (toPar c) := by
  induction c <;> simp only [map, toPar, PCmd.map, *]

/-- On an included sequential tree the parallel handler is arbitrary. -/
theorem fold_toPar (s : R) (a : A → R) (q : R → R → R) (i : G → R → R → R)
    (l : G → R → R) (p : R → R → R) (c : Cmd A G) :
    PCmd.fold s a q i l p (toPar c) = fold s a q i l c := by
  induction c <;> simp only [toPar, PCmd.fold, fold, *]

end Cmd

namespace PCmd

@[simp] theorem map_id (c : PCmd A G) : map id id c = c := by
  induction c <;> simp only [map, id_eq, *]

theorem map_comp (f : A → A') (g : G → G') (f' : A' → A'') (g' : G' → G'')
    (c : PCmd A G) : map f' g' (map f g c) = map (f' ∘ f) (g' ∘ g) c := by
  induction c <;> simp only [map, Function.comp_apply, *]

theorem map_injective {f : A → A'} {g : G → G'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  intro c d h
  induction c generalizing d <;> cases d <;> try rfl
  all_goals injection h <;> congr 1 <;> solve_by_elim

/-- Mapping before folding leaves the parallel handler unchanged. -/
theorem fold_map (f : A → A') (g : G → G') (s : R) (a : A' → R)
    (q : R → R → R) (i : G' → R → R → R) (l : G' → R → R)
    (p : R → R → R) (c : PCmd A G) :
    fold s a q i l p (map f g c) = fold s (a ∘ f) q (i ∘ g) (l ∘ g) p c := by
  induction c <;> simp only [map, fold, Function.comp_apply, *]

end PCmd
end Silmaril.Semantics.While.Syntax
