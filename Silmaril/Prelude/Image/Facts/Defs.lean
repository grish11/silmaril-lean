module

public import Silmaril.Prelude.Image.Defs
public import Silmaril.Prelude.Read.Defs

/-! # Propositions about specific observations -/

@[expose] public section

namespace Silmaril

universe u v w x y
variable {S : Type u} {T : Type v} {U : Type w} {V : Type x} {W : Type y}

/-- Certify a predicate of a singleton image, without requiring an evaluator
or a global determinism hypothesis. -/
class Image.Satisfies [Image V S] (s : S) (p : V → Prop) : Prop where
  witness : ∃ v, CanonImage s v ∧ p v

/-- Binary append on values, with three potentially different carriers. -/
abbrev Image.Appends (V : Type x) [Append V] [Image V S] [Image V T] [Image V U]
    (a : S) (b : T) (c : U) :=
  Satisfies a fun x : V => Satisfies b fun y : V => CanonImage c (x ++ y)

/-- Typeclass interface to a successful universal read. Inputs can be multivalued. -/
class Reads [Image V S] [Image W T] (R : ReadRange V W) (a : S) (b : T) : Prop where
  both : ReadBoth R a b

end Silmaril
