module

public import Silmaril.SSA.CalculusInstitution.KleisliImageModels

/-!
# Equivalence on the representable Freyd models

A new extension of Neel Krishnaswami's indexed models. The choice of
representatives depends only on the background, so it is unchanged by
every signature reduct. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (Sig IndexedElgotFreyd Distributive StrongElgotMonad)

universe u v
variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- Membership carries no choice of representing objects. -/
abbrev Background := {K : IndexedElgotFreyd.{v} V // Representable K.toIndexedFreyd}
abbrev underlying : Background V → IndexedElgotFreyd.{v} V := Subtype.val
abbrev Image (S : Sig) := Model (underlying V) S

def kleisli (T : ULift.{v + 1} (StrongElgotMonad V)) : Background V :=
  ⟨monadBackground T, (ofMonad T.down.toStrongMonad).representable⟩

abbrev includeImage (S : Sig) : Image V S ⥤ Categorical V S :=
  modelInclusion id (underlying V) S

def includeFullyFaithful (S : Sig) : (includeImage V S).FullyFaithful :=
  inclusionFullyFaithful id (underlying V) S

abbrev toImage (S : Sig) : Monadic V S ⥤ Image V S :=
  modelInclusion (underlying V) (kleisli V) S

def toImageFullyFaithful (S : Sig) : (toImage V S).FullyFaithful :=
  inclusionFullyFaithful (underlying V) (kleisli V) S

theorem factor (S : Sig) : toImage V S ⋙ includeImage V S = embed V S := rfl

variable {V} {S T : Sig}

/-- Lift a model in the essential image without changing a primitive. -/
def ofEssImage (I : Categorical V S) (h : (embed V S).essImage I) : Image V S :=
  ⟨⟨I.bg, (essImage_iff I).mp h⟩, I.interp⟩

noncomputable section

def recover (I : Image V S) : Monadic V S :=
  realize ((includeImage V S).obj I) I.bg.property.choose

/-- Both directions are the representing bijections. -/
def encoding (I : Image V S) : I ≅ (toImage V S).obj (recover I) :=
  (Groupoid.isoEquivHom _ _).symm
    ⟨I.bg.property.choose.equiv, I.bg.property.choose.encode_iter, rfl⟩

variable (V S)

/-- Decode, apply the model arrow, and encode in the target representation. -/
def reconstruct : Image V S ⥤ Monadic V S where
  obj := recover
  map {I J} e := (toImageFullyFaithful V S).preimage ((encoding I).inv ≫ e ≫ (encoding J).hom)
  map_id I := by simp
  map_comp e f := by rw [← Functor.FullyFaithful.preimage_comp]; simp

/-- Reconstruction is inverse to the Kleisli inclusion up to natural
isomorphism of interpretations. -/
def equivalence : Monadic V S ≌ Image V S where
  functor := toImage V S
  inverse := reconstruct V S
  unitIso := NatIso.ofComponents
    (fun M => (toImageFullyFaithful V S).preimageIso (encoding ((toImage V S).obj M)))
    (by intro X Y f; apply (toImageFullyFaithful V S).map_injective; simp [reconstruct])
  counitIso := NatIso.ofComponents (fun I => (encoding I).symm)
    (by intro X Y f; simp [reconstruct])
  functor_unitIso_comp M := by exact (encoding ((toImage V S).obj M)).hom_inv_id

variable {V S}

/-- The action on computations is conjugation by the two representations. -/
theorem reconstruct_map {I J : Image V S} (e : I ⟶ J) {Δ A : V}
    (g : Δ ⟶ I.bg.property.choose.obj A) :
    ((reconstruct V S).map e).equiv.fwd g =
      J.bg.property.choose.encode (e.equiv.fwd (I.bg.property.choose.decode g)) := rfl

theorem recover_restrict (f : SigMap T S) (I : Image V S) :
    recover (I.restrict f) = (recover I).restrict f :=
  realize_restrict ((includeImage V S).obj I) I.bg.property.choose f

/-- Equality of functors, including their action on isomorphisms. -/
theorem reconstruct_reduct (f : SigMap T S) :
    reduct (underlying V) f ⋙ reconstruct V T = reconstruct V S ⋙ reduct monadBackground f :=
  Functor.hext (recover_restrict f)
    (fun I J _ => ModelIso.hext (recover_restrict f I) (recover_restrict f J) .rfl)

/-- The unit and counit commute with reduct. Heterogeneous equality accounts
for the object equality `recover_restrict`. -/
theorem unit_restrict (f : SigMap T S) (M : Monadic V S) :
    HEq ((equivalence V T).unitIso.hom.app (M.restrict f))
      ((reduct monadBackground f).map ((equivalence V S).unitIso.hom.app M)) :=
  ModelIso.hext rfl (recover_restrict f ((toImage V S).obj M)) .rfl

theorem counit_restrict (f : SigMap T S) (I : Image V S) :
    HEq ((equivalence V T).counitIso.hom.app (I.restrict f))
      ((reduct (underlying V) f).map ((equivalence V S).counitIso.hom.app I)) :=
  ModelIso.hext (congrArg (toImage V T).obj (recover_restrict f I)) rfl .rfl

/-- Reconstruction on the contravariant functor of model groupoids. -/
def reconstruction (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V] :
    groupoids (underlying V) ⟶ groupoids (monadBackground (V := V)) where
  app S := (reconstruct V S.unop).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (reconstruct_reduct f.unop)

end
end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
