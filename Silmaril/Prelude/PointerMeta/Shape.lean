module

public import Silmaril.Prelude.PointerMeta.Defs
public import Silmaril.Prelude.CReflect.Defs

/-! # Pointer classifications for reflected fields and stored alternatives -/

@[expose] public section
namespace Silmaril.PointerMeta

open CReflect

/-- Only an individual child lookup can fall back to unknown. Keep this
parameter on generated instances to use the caller's selected evidence. -/
class Child (U : Type) where
  evidence : HasPointerInfo U

instance (U : Type) [e : HasPointerInfo U] : Child U := ⟨e⟩
instance (priority := low) (U : Type) : Child U := ⟨⟨.unknown⟩⟩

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

def stored : Info := c.policy.summary (variants T).summary

instance (priority := low) : HasPointerInfo T := ⟨stored T⟩

end Silmaril.PointerMeta
