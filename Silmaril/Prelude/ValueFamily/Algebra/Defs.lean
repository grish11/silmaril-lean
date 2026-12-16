module

public import Silmaril.Prelude.ValueFamily.Defs

/-! Disjoint concatenation of small field families. Names need not be unique. -/

@[expose] public section
namespace Silmaril.ValueFamily

/-- The empty family key. -/
inductive Nil : Type

instance : Family Nil := ⟨Empty, fun _ => Unit⟩
instance : Labels Nil := ⟨Empty.elim⟩
instance : Ordered Nil := ⟨0, Empty.elim, Fin.elim0, (fun t => nomatch t), fun i => Fin.elim0 i⟩

/-- A fresh family key, even when the two inputs use the same tag vocabulary. -/
inductive Pair (F G : Type) : Type

namespace Pair

variable {F G : Type} [Family.{0,0,0} F] [Family.{0,0,0} G]

instance : Family (Pair F G) := ⟨Tag F ⊕ Tag G, Sum.elim (El F) (El G)⟩

instance [Labels F] [Labels G] : Labels (Pair F G) :=
  ⟨Sum.elim (label? F) (label? G)⟩

instance [Ordered F] [Ordered G] : Ordered (Pair F G) where
  count := Ordered.count F + Ordered.count G
  toFin := Sum.elim (Fin.castAdd (Ordered.count G) ∘ toFin F) (Fin.natAdd (Ordered.count F) ∘ toFin G)
  fromFin := Fin.addCases (Sum.inl ∘ fromFin F) (Sum.inr ∘ fromFin G)
  from_to t := by cases t <;> simp [toFin, fromFin, Ordered.from_to]
  to_from i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [toFin, fromFin, Ordered.to_from]

def split (f : Tuple (Pair F G)) : Tuple F × Tuple G :=
  (fun t => f (.inl t), fun t => f (.inr t))

def join (p : Tuple F × Tuple G) : Tuple (Pair F G)
  | .inl t => p.1 t
  | .inr t => p.2 t

@[simp] theorem join_split (f : Tuple (Pair F G)) : join (split f) = f := by
  funext t; cases t <;> rfl

@[simp] theorem split_join (p : Tuple F × Tuple G) : split (join p) = p := rfl

end Pair
end Silmaril.ValueFamily
