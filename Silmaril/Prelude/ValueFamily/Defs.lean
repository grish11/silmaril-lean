module

public import Silmaril.Prelude.TypeFamily.Defs

/-! # Value reflection indexed by a tag vocabulary

Tags and payload types are independent of the carrier, storage and byte policy.
Weak operations require neither names, finite cardinality nor inverse laws.
-/

@[expose] public section
namespace Silmaril.ValueFamily

universe u v w
variable {τ : Type u} {T : Type w}

class Family (τ : Type u) where
  type : τ → Type v

abbrev El [Family τ] (t : τ) := Family.type t

abbrev family (τ : Type u) [Family τ] : TypeFamily τ := ⟨El⟩

class Labels (τ : Type u) where
  label? : τ → Option String

/-- Declaration order may differ from an external ordering of the tags. -/
class Ordered (τ : Type u) where
  count : Nat
  toFin : τ → Fin count
  fromFin : Fin count → τ
  from_to : ∀ t, fromFin (toFin t) = t
  to_from : ∀ i, toFin (fromFin i) = i

abbrev Tuple (τ : Type u) [Family τ] := (t : τ) → El t
abbrev Sum (τ : Type u) [Family τ] := Sigma (El (τ := τ))

class ProjectFieldTo (T : Type w) (t : τ) (U : Type v) where
  project : T → U

abbrev ProjectField (T : Type w) [Family τ] (t : τ) := ProjectFieldTo T t (El t)

class Intersection (T : Type w) (τ : Type u) [Family τ] where
  project : (t : τ) → T → El t

abbrev project [Family τ] [Intersection T τ] (t : τ) (x : T) : El t :=
  Intersection.project t x

instance (priority := low) [Family τ] [Intersection T τ] (t : τ) : ProjectField T t :=
  ⟨project t⟩

abbrev fields [Family τ] [Intersection T τ] (x : T) : Tuple τ := fun t => project t x

/-- Successful assembly is exact. Every reflected value supplies an admissible tuple. -/
class PartialProduct (T : Type w) (τ : Type u) [Family τ] [Intersection T τ] where
  assemble? : Tuple τ → Option T
  project_assemble? : ∀ f x, assemble? f = some x → ∀ t, project t x = f t
  assemble?_project : ∀ x, assemble? (fields x) = some x

class Product (T : Type w) (τ : Type u) [Family τ] [Intersection T τ] where
  assemble : Tuple τ → T
  project_assemble : ∀ f t, project t (assemble f) = f t
  assemble_project : ∀ x, assemble (fields x) = x

class InjectVariantFrom (T : Type w) (t : τ) (U : Type v) where
  inject : U → T

abbrev InjectVariant (T : Type w) [Family τ] (t : τ) := InjectVariantFrom T t (El t)

/-- Constructors may have overlapping images. -/
class Union (T : Type w) (τ : Type u) [Family τ] where
  inject : (t : τ) → El t → T

abbrev inject [Family τ] [Union T τ] (t : τ) (a : El t) : T := Union.inject t a

instance (priority := low) [Family τ] [Union T τ] (t : τ) : InjectVariant T t :=
  ⟨inject t⟩

/-- Recovery assumes the caller knows the arm. Other inputs are unconstrained. -/
class KnownArm (T : Type w) (τ : Type u) [Family τ] [Union T τ] where
  recover? : (t : τ) → T → Option (El t)
  recover_inject : ∀ t a, recover? t (inject t a) = some a

class GetTag (T : Type w) (τ : Type u) where
  getTag : T → τ

abbrev getTag [GetTag T τ] (x : T) : τ := GetTag.getTag x

/-- Discovery agrees with every constructor. This alone does not recover payloads. -/
class LawfulTag (T : Type w) (τ : Type u) [Family τ] [Union T τ] [GetTag T τ] : Prop where
  getTag_inject : ∀ (t : τ) (a : El t), getTag (inject t a : T) = t

class Variant (T : Type w) (τ : Type u) [Family τ] [GetTag T τ] where
  payload : (x : T) → El (getTag x : τ)

abbrev unpack [Family τ] [GetTag T τ] [Variant T τ] (x : T) : Sum τ :=
  ⟨getTag x, Variant.payload x⟩

abbrev pack [Family τ] [Union T τ] (s : Sum τ) : T := inject s.1 s.2

/-- Two-sided inverse between values and the dependent sum of payloads. -/
class Coproduct (T : Type w) (τ : Type u) [Family τ]
    [Union T τ] [GetTag T τ] [Variant T τ] : Prop where
  unpack_inject : ∀ (t : τ) (a : El t), unpack (inject t a : T) = ⟨t, a⟩
  inject_unpack : ∀ (x : T), pack (unpack x : Sum τ) = x

end Silmaril.ValueFamily
