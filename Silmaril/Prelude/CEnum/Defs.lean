module

public import Silmaril.Prelude.CLayout.Defs

/-! # C discriminants

The closed tag forgets constructor payloads. Only the tag has an inverse
on valid integer codes. No law requires reconstructing the original value.
-/

@[expose] public section

namespace Silmaril
universe u v

/-- A projection and a partial bijection between tags and their integer codes. -/
class CEnum (T : Type u) where
  Tag : Type
  Code : Type
  project : T → Tag
  encode : Tag → Code
  decode : Code → Option Tag
  decode_encode (t : Tag) : decode (encode t) = some t
  encode_decode {c : Code} {t : Tag} : decode c = some t → encode t = c

namespace CEnum

attribute [reducible] Tag Code

variable {T : Type u} [CEnum T]

/-- Extract just the integer discriminant. -/
def flatten (x : T) : Code T := encode (project x)

def Valid (T : Type u) [CEnum T] (c : Code T) : Prop := (decode c).isSome

instance (c : Code T) : Decidable (Valid T c) := inferInstanceAs (Decidable (decode c).isSome)

abbrev Closed (T : Type u) [CEnum T] := {c : Code T // Valid T c}

def toClosed (t : Tag T) : Closed T :=
  ⟨encode t, by simp [Valid, decode_encode]⟩

def ofClosed (c : Closed T) : Tag T := (decode c.val).get c.property

/-- An open discriminant preserves every integer, including reserved codes. -/
structure Open (T : Type u) [CEnum T] where
  raw : Code T

def Open.known? (c : Open T) : Option (Tag T) := decode c.raw

def toOpen (x : T) : Open T := ⟨flatten x⟩

instance : Coe T (Open T) := ⟨toOpen⟩
instance : CoeOut (Open T) (Code T) := ⟨Open.raw⟩
instance [CLayout.HasType (Code T)] : CLayout.HasType (Open T) :=
  ⟨CLayout.HasType.ty (Code T)⟩

/-- Reuse a tag vocabulary without assuming an inverse for the payload projection. -/
abbrev pullback {U : Type v} (e : CEnum T) (f : U → T) : CEnum U :=
  { e with project := fun x => e.project (f x) }

/-- Look up a code using the same encoding function used for flattening. -/
def lookup {α β : Type} [DecidableEq β] (code : α → β) (tags : List α) (c : β) : Option α :=
  tags.find? fun a => decide (code a = c)

/-- A finite decoder needs one computation proof per tag. The reverse law
holds for all inputs by the specification of list search. -/
abbrev ofList {α β : Type} [DecidableEq β] (code : α → β) (tags : List α)
    (h : ∀ a, lookup code tags (code a) = some a) : CEnum α where
  Tag := α
  Code := β
  project := id
  encode := code
  decode := lookup code tags
  decode_encode := h
  encode_decode {c} {_} h := of_decide_eq_true
    (List.find?_some (p := fun a => decide (code a = c)) h)

end CEnum
end Silmaril
