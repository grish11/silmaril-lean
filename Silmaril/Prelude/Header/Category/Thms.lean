module

public import Silmaril.Prelude.Header.Category.Comparison.Thms
public import Silmaril.Prelude.Header.Category.Restriction.Thms
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Universal objects

In the specific category, the unique map reads the header. For inclusion
morphisms the target has one point, whose image is maximal or minimal.
-/

@[expose] public section

namespace Silmaril.Header

open CategoryTheory CategoryTheory.Limits

universe u
variable (R : Type u) [Blob.Image R] [Blob.Canon R] [Faithful R]

namespace SpecificObj

def toRaw (X : SpecificObj R) : X ⟶ raw R :=
  ObjectProperty.homMk ⟨X.obj.value, fun _ => rfl⟩

def rawTerminal : IsTerminal (raw R) :=
  IsTerminal.ofUniqueHom (toRaw R) fun _ f =>
    ObjectProperty.hom_ext _ (SpecificBundle.Hom.ext (funext f.hom.respects))

def rawOpInitial : IsInitial (Opposite.op (raw R)) := (rawTerminal R).op

variable (P : R → Prop)

def toRestricted (X : SpecificObj R P) : X ⟶ restricted R P :=
  ObjectProperty.homMk ⟨fun x => ⟨X.obj.value x, X.property x⟩, fun _ => rfl⟩

def restrictedTerminal : IsTerminal (restricted R P) :=
  IsTerminal.ofUniqueHom (toRestricted R P) fun _ f =>
    ObjectProperty.hom_ext _ (SpecificBundle.Hom.ext (funext fun x => Subtype.ext (f.hom.respects x)))

def restrictedOpInitial : IsInitial (Opposite.op (restricted R P)) :=
  (restrictedTerminal R P).op

/-- A named, proof-bearing carrier representing exactly the predicate subtype. -/
def isoRestricted (X : SpecificObj R P) (e : X.obj.carrier ≃ {r // P r})
    (ok : ∀ x, (e x).val = X.obj.value x) : X ≅ restricted R P where
  hom := ObjectProperty.homMk ⟨e, ok⟩
  inv := ObjectProperty.homMk ⟨e.symm, fun y =>
    (ok _).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))⟩
  hom_inv_id := ObjectProperty.hom_ext _ (SpecificBundle.Hom.ext (funext e.symm_apply_apply))
  inv_hom_id := ObjectProperty.hom_ext _ (SpecificBundle.Hom.ext (funext e.apply_symm_apply))

def terminalOfEquiv (X : SpecificObj R P) (e : X.obj.carrier ≃ {r // P r})
    (ok : ∀ x, (e x).val = X.obj.value x) : IsTerminal X :=
  (restrictedTerminal R P).ofIso (isoRestricted R P X e ok).symm

end SpecificObj

namespace ImagesObj

variable (P : R → Prop)

/-- One point representing every admissible header. -/
def full : ImagesObj R .preserve P :=
  ofRel R .preserve PUnit (fun _ r => P r) P fun _ _ h => h

/-- One point representing no headers. The carrier itself is inhabited. -/
def empty : ImagesObj R .reflect P :=
  ofRel R .reflect PUnit (fun _ _ => False) P fun _ _ h => h.elim

def fullTerminal : IsTerminal (full R P) :=
  IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk ⟨fun _ => .unit, X.property⟩)
    fun _ _ => ObjectProperty.hom_ext _ (ImagesBundle.Hom.ext rfl)

def emptyTerminal : IsTerminal (empty R P) :=
  IsTerminal.ofUniqueHom (fun _ => ObjectProperty.homMk ⟨fun _ => .unit, fun _ _ h => h.elim⟩)
    fun _ _ => ObjectProperty.hom_ext _ (ImagesBundle.Hom.ext rfl)

end ImagesObj
end Silmaril.Header
