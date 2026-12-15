module

public import Silmaril.Prelude.Blob.Defs

/-! # Exact representations through two independent image relations -/

@[expose] public section

namespace Silmaril.Blob

universe u v w

/-- All complete representations of an AST. No encoder or decoder is assumed. -/
abbrev Format (A : Type u) := A → Blob → Prop

variable {A : Type u} {S : Type v} {V : Type w}

/-- Select a byte interpretation without changing the native image of any carrier. -/
structure Format.View (R : Format A) where
  ast : A

instance {R : Format A} : Image (Format.View R) := ⟨fun x b => R x.ast b⟩

/-- Some byte image of the source represents some AST image of the value.
Both images must exist. Neither needs to be a singleton. -/
class IsFormat (R : Format A) [Image S] [Silmaril.Image A V] (s : S) (v : V) : Prop where
  witness : ∃ b a, IsImage s b ∧ Silmaril.IsImage v a ∧ R a b

/-- Uniqueness of the entire representation language at each AST. -/
class Format.Deterministic (R : Format A) : Prop where
  unique : ∀ {a b c}, R a b → R a c → b = c

/-- A complete byte string describes at most one AST. -/
class Format.Unambiguous (R : Format A) : Prop where
  unique : ∀ {a c b}, R a b → R c b → a = c

end Silmaril.Blob
