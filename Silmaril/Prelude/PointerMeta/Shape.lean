module

public import Silmaril.Prelude.PointerMeta.Storage
public import Silmaril.Prelude.PointerMeta.Pointer
public import Silmaril.Prelude.CReflect.Defs

/-! # Pointer classifications for reflected fields and stored alternatives -/

@[expose] public section
namespace Silmaril.PointerMeta

open CReflect

/-- A tag-only declaration erases its source fields. A tagged union stores
both a tag and one of the alternatives. -/
inductive Policy where
  | payloads
  | tagged (tag : Info)
  | tagOnly (tag : Info)
  deriving DecidableEq, Repr

def Policy.summary (policy : Policy) (alternatives : Info) : Info :=
  match policy with
  | .payloads => alternatives
  | .tagged tag => (Fields.mk [tag, alternatives].get).summary
  | .tagOnly tag => tag

variable (T : Type) [HasShape T]

/-- A heterogeneous provider can tabulate evidence at the variant's declared type. -/
class ArmInfo where
  child : (v : (shapeOf T).variants.Index) → HasPointerInfo ((shapeOf T).variants.type v)

instance (priority := low) : ArmInfo T := ⟨fun _ => ⟨.unknown⟩⟩

/-- Each entry is indexed by the actual declared field type. -/
class Children where
  child : (v : (shapeOf T).variants.Index) → (i : ((shapeOf T).fields v).Index) →
    HasPointerInfo (((shapeOf T).fields v).type i)
  policy : Policy

variable [c : Children T]

/-- Overrides can only fill unknown entries in the selected table. -/
class Overrides where
  info : (v : (shapeOf T).variants.Index) → ((shapeOf T).fields v).Index → Info
  refines : ∀ v i, (c.child v i).info.Refines (info v i)

instance (priority := low) : Overrides T :=
  ⟨fun v i => (c.child v i).info, fun _ _ => .inr rfl⟩

variable [o : Overrides T]

def fields (v : (shapeOf T).variants.Index) : Fields ((shapeOf T).fields v).count :=
  ⟨fun i => o.info v (((shapeOf T).fields v).fromFin i)⟩

def variants : Fields (shapeOf T).variants.count :=
  ⟨fun v => (fields T ((shapeOf T).variants.fromFin v)).summary⟩

/-- Return the declaration's own index type, using its certified Fin ordering. -/
def positions (s : Slots) (fs : Fields s.count) (p : Info → Bool) : List s.Index :=
  (fs.indices p).map s.fromFin

def select (v : (shapeOf T).variants.Index) (p : Info → Bool) :=
  positions ((shapeOf T).fields v) (fields T v) p

def direct (v : (shapeOf T).variants.Index) := select T v (· == .direct)
def indirect (v : (shapeOf T).variants.Index) := select T v (· == .indirect)
def either (v : (shapeOf T).variants.Index) := select T v Info.hasPointer
def unknown (v : (shapeOf T).variants.Index) := select T v (· == .unknown)

/-- One source field, retaining its variant and that variant's index type. -/
abbrev Path := (v : (shapeOf T).variants.Index) × ((shapeOf T).fields v).Index

def Path.ordinal (x : Path T) : Nat × Nat :=
  (((shapeOf T).variants.toFin x.1).val, (((shapeOf T).fields x.1).toFin x.2).val)

def Path.Before (x y : Path T) : Prop :=
  (x.ordinal T).1 < (y.ordinal T).1 ∨
    ((x.ordinal T).1 = (y.ordinal T).1 ∧ (x.ordinal T).2 < (y.ordinal T).2)

/-- No tag contributes no pointers. A stored tag must be checked separately. -/
def Policy.tagInfo : Policy → Info
  | .payloads => .free
  | .tagged tag | .tagOnly tag => tag

def Policy.storesPayload : Policy → Bool
  | .payloads | .tagged _ => true
  | .tagOnly _ => false

/-- All stored payload positions in variant order, then field order.
An enclosing tag is separate from the payload and has no source field index. -/
def paths (p : Info → Bool) : List (Path T) :=
  if c.policy.storesPayload then
    (List.finRange (shapeOf T).variants.count).flatMap fun j =>
      let v := (shapeOf T).variants.fromFin j
      (select T v p).map fun i => ⟨v, i⟩
  else []

def directPaths := paths T (· == .direct)
def indirectPaths := paths T (· == .indirect)
def eitherPaths := paths T Info.hasPointer
def unknownPaths := paths T (· == .unknown)

def stored : Info := c.policy.summary (variants T).summary

instance (priority := low) : HasPointerInfo T := ⟨stored T⟩

end Silmaril.PointerMeta
