module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Defs

/-! Semantic observations. Neither decidability nor a provider is required. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

inductive Fact where
  | complete (archive : List Row)
  | present (path : String) (node : Node)
  | vacant (root : String)
  | reserved (root : String)

/-- A missing fact makes no assertion. In particular, vacancy is positive evidence
of a negative lookup and non-reservation. -/
abbrev Facts := Fact → Prop

namespace Facts

def Subset (a b : Facts) : Prop := ∀ f, a f → b f
def Equiv (a b : Facts) : Prop := ∀ f, a f ↔ b f

def union (a b : Facts) : Facts := fun f => a f ∨ b f

def Occupied (a : Facts) (r : String) : Prop :=
  a (.reserved r) ∨ ∃ p n, a (.present p n) ∧ top p = r

/-- Consistency of the observation vocabulary, independent of row validity. -/
structure Consistent (a : Facts) : Prop where
  archive : ∀ xs ys, a (.complete xs) → a (.complete ys) → xs = ys
  node : ∀ p m n, a (.present p m) → a (.present p n) → m = n
  vacant : ∀ r, a (.vacant r) → ¬Occupied a r
  absent : ∀ r n, a (.vacant r) → ¬a (.present r n)

end Facts

structure World where
  has : Facts
  consistent : has.Consistent

/-- The extra premise on union rules out conflicting facts from different worlds. -/
def World.join (a b : World) (compatible : (a.has.union b.has).Consistent) : World :=
  ⟨a.has.union b.has, compatible⟩

/-- A logical input view at one instant. -/
structure View where
  archive : List Row
  fs : Vfs
  reserved : String → Bool

/-- Lifetime validity is a separate assumption. Omitted facts need not be stable.
An absent top-level name excludes the whole subtree. -/
structure Stable {steps : Nat} (a : Facts) (v : Fin (steps + 1) → View) : Prop where
  archive : ∀ t xs, a (.complete xs) → (v t).archive = xs
  present : ∀ t p n, a (.present p n) → (v t).fs p = some n
  vacant : ∀ t r, a (.vacant r) → (v t).fs r = none ∧ (v t).reserved r = false
  reserved : ∀ t r, a (.reserved r) → (v t).reserved r = true
  roots : ∀ t p, (v t).fs (top p) = none → (v t).fs p = none

end Silmaril.Formats.Sqlite.Sqlar.Logical
