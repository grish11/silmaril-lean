module

public import Silmaril.Prelude.LayoutRep.Thms
public import Silmaril.Prelude.StructLayout.Builder.Thms

/-! # Lifting byte masks through typed field placement -/

@[expose] public section
namespace Silmaril.LayoutRep

open StructLayout
variable {S : Type} {m : Mode}

/-- The proof concerns the *captured* interpretation, which may differ
from a current default for the same field type. -/
structure FieldMask (f : Field S m) where
  mask : S → Nat → Bool
  padding_irrel : ∀ {x a b}, f.Valid x (Blob.ofBytes a) → b.size = a.size →
    Agree (mask x) a b → f.Valid x (Blob.ofBytes b)

def FieldMask.ofModel (f : Field S m) {g : f.Ty → Layout} (M : Model f.Ty g)
    (eq : ∀ x b, f.Valid x (Blob.ofBytes b) ↔ M.valid (f.get x) b) : FieldMask f :=
  ⟨fun x => M.mask (f.get x), fun ha hs hm =>
    (eq _ _).mpr (M.padding_irrel ((eq _ _).mp ha) hs hm)⟩

/-- A stronger sufficient condition for precision, useful for deterministic
payloads with arbitrary padding. -/
def FieldMask.Determined {f : Field S m} (F : FieldMask f) : Prop :=
  ∀ x a b, f.Valid x (Blob.ofBytes a) → f.Valid x (Blob.ofBytes b) → Agree (F.mask x) a b

def schemaGeometry (L : Schema S m) (x : S) : Layout :=
  ⟨L.byteLength x, L.alignment, L.alignment_pos⟩

def staticGeometry (L : Static S) : Layout := ⟨L.width, L.alignment, L.alignment_pos⟩

/-- Supply one mask per field, in declaration order. -/
abbrev Members (L : Schema S m) := (i : L.Index) → FieldMask (L.field i)

/-- Translate a payload mask to enclosing coordinates. -/
def shifted (span : Span) (mask : Nat → Bool) (k : Nat) : Bool :=
  span.start ≤ k && k < span.stop && mask (k - span.start)

def Members.mask {L : Schema S m} (fs : Members L) (x : S) (k : Nat) : Bool :=
  (L.planFor x).rows.any fun (i, r) => shifted r.span ((fs i).mask x) k

end Silmaril.LayoutRep
