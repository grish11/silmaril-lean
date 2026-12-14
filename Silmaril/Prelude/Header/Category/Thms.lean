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

variable {R P} {Q : R → Prop}

/-- Relax only the proof attached to a restricted raw value. -/
def restrictedMap (h : ∀ r, P r → Q r) :
    (inclusion h).obj (restricted R P) ⟶ restricted R Q :=
  toRestricted R Q _

theorem toRestricted_inclusion (h : ∀ r, P r → Q r) (X : SpecificObj R P) :
    (inclusion h).map (toRestricted R P X) ≫ restrictedMap h =
      toRestricted R Q ((inclusion h).obj X) := rfl

theorem restrictedMap_comp {S : R → Prop} (h : ∀ r, P r → Q r) (k : ∀ r, Q r → S r) :
    (inclusion k).map (restrictedMap h) ≫ restrictedMap k =
      restrictedMap (fun r e => k r (h r e)) := rfl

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

/-- Equality morphisms classify the whole set of possible raw values. -/
def subsets : ImagesObj R .exact P :=
  ofRel R .exact {A : R → Prop // ∀ r, A r → P r} (fun A r => A.val r) P
    fun A => A.property

def toSubsets (X : ImagesObj R .exact P) : X ⟶ subsets R P :=
  ObjectProperty.homMk ⟨fun x => ⟨X.obj.mem x, X.property x⟩, fun _ _ => Iff.rfl⟩

def subsetsTerminal : IsTerminal (subsets R P) :=
  IsTerminal.ofUniqueHom (toSubsets R P) fun _ f =>
    ObjectProperty.hom_ext _ (ImagesBundle.Hom.ext (funext fun x =>
      Subtype.ext (funext fun r => propext (f.hom.respects x r).symm)))

/-- A forward map from a nonempty carrier to the empty carrier cannot exist,
even when inclusion points backwards. -/
theorem not_initial_of_point {m : Mode} (X : ImagesObj R m P) (x : X.obj.carrier) :
    ¬ Nonempty (IsInitial X) := fun ⟨t⟩ =>
  PEmpty.elim ((t.to (ofRel R m PEmpty (fun _ _ => False) P fun _ _ h => h.elim)).hom.fn x)

/-- A preserving map from the full point to raw would collapse distinct headers. -/
theorem raw_not_preserving_terminal {r s : R} (hne : r ≠ s) :
    ¬ Nonempty (IsTerminal (SpecificObj.asImages .preserve (SpecificObj.raw R))) := by
  rintro ⟨t⟩
  let f := t.from (full R fun _ => True)
  exact hne ((f.hom.respects .unit r trivial).trans (f.hom.respects .unit s trivial).symm)

theorem raw_not_reflecting_terminal :
    ¬ Nonempty (IsTerminal (SpecificObj.asImages .reflect (SpecificObj.raw R))) := by
  rintro ⟨t⟩
  let f := t.from (empty R fun _ => True)
  exact f.hom.respects .unit (f.hom.fn .unit) rfl

end ImagesObj
end Silmaril.Header
