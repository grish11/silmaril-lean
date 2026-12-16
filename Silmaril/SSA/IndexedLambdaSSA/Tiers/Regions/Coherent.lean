module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Equations
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Retaining region witnesses over the coherent and ordered λSSA models -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions

open CategoryTheory CategoryTheory.Limits Silmaril.Isotope Silmaril.Logic.Institution
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε} {i : Native.NativeIndex τ}

section Pullback

variable (I : InstrSig τ ε ⥤ Room.{0,0,1}) (f : sentences ⟶ sentenceFunctor I)

/-- Use the old model category and test on the image of a selected equation. -/
def along : ClassicInstitution (InstrSig τ ε) where
  Sen := sentences
  Mod := modelFunctor I
  Sat P M e := (I.obj P).Sat M (f.app P e)
  satisfaction g M e := by
    change (I.obj _).Sat M (f.app _ (sentences.map g e)) ↔ _
    rw [f.naturality_apply]
    exact (I.map g).sat M (f.app _ e)

def project : (along I f).toRoomFunctor ⟶ I where
  app P := ⟨f.app P, 𝟭 _, fun _ _ => Iff.rfl⟩
  naturality _ _ g := Room.hom_ext (funext (f.naturality_apply g)) rfl

end Pullback

noncomputable section

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (p : Profile)

section Equality

variable [FreydCategory.CentralUnit J]

def eraseEq : sentences (τ := τ) (ε := ε) ⟶ sentenceFunctor (Native.regionInst J) where
  app _ := ↾Sentence.forget
  naturality _ _ g := ConcreteCategory.hom_ext _ _ (Sentence.forget_map g)

/-- Keep derivations in the sentences. Coherence makes the test independent of them. -/
def binary : InstrSig τ ε ⥤ Room := (along _ (eraseEq J)).toRoomFunctor

def coherent : InstrSig τ ε ⥤ Room := Institution.present (binary J) (equations p)

def coherentIso : coherent (τ := τ) (ε := ε) J p ≅ binary J :=
  Institution.toBinary (binary J) (equations p)

/-- To return to the existing extrinsic institution, forget the intermediate types. -/
def forgetCoherent : coherent (τ := τ) (ε := ε) J p ⟶ Institution.regionInst J p :=
  (coherentIso J p).hom ≫ project _ (eraseEq J) ≫ (Institution.regionIso J p).inv

theorem forgetCoherent_equate (a b : Side p P i) :
    ((forgetCoherent J p).app P).sen (equate a b) = a.term.equate b.term :=
  (Institution.regionEquations p P).symm_apply_eq.mpr (forget_equate a b)

theorem coherent_map (g : P ⟶ Q) (a b : Side p P i) :
    ((coherent J p).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Q).injective (Institution.map_expand (binary J) (equations p) g _)

theorem coherent_reduct (g : P ⟶ Q) :
    ((coherent J p).map g).mod = ((Native.regionInst J).map g).mod := rfl

theorem sat_coherent (M : ((coherent J p).obj P).Mod) (a b : Side p P i) :
    ((coherent J p).obj P).Sat M (equate a b) ↔
      ((Institution.regionInst J p).obj P).Sat M (a.term.equate b.term) :=
  iff_of_eq (congrArg ((Native.regionInst J).obj P |>.Sat M) (forget_equate a b))

theorem sat_coherent_of_code (M : ((coherent J p).obj P).Mod) (a b : Side p P i)
    (h : a.native.1 = b.native.1) : ((coherent J p).obj P).Sat M (equate a b) := by
  change ((Native.regionInst J).obj P).Sat M ⟨i, forget a.native, forget b.native⟩
  rw [show forget a.native = forget b.native from Subtype.ext h]
  rfl

end Equality

def eraseLe : sentences (τ := τ) (ε := ε) ⟶ sentenceFunctor (Native.Ordered.orderedRegionInst J) where
  app _ := ↾Sentence.forget
  naturality _ _ g := ConcreteCategory.hom_ext _ _ (Sentence.forget_map g)

def binaryOrdered : InstrSig τ ε ⥤ Room := (along _ (eraseLe J)).toRoomFunctor

def ordered : InstrSig τ ε ⥤ Room := Institution.present (binaryOrdered J) (equations p)

def orderedIso : ordered (τ := τ) (ε := ε) J p ≅ binaryOrdered J :=
  Institution.toBinary (binaryOrdered J) (equations p)

def forgetOrdered : ordered (τ := τ) (ε := ε) J p ⟶ Institution.orderedRegionInst J p :=
  (orderedIso J p).hom ≫ project _ (eraseLe J) ≫ (Institution.orderedRegionIso J p).inv

theorem forgetOrdered_equate (a b : Side p P i) :
    ((forgetOrdered J p).app P).sen (equate a b) = a.term.equate b.term :=
  (Institution.regionEquations p P).symm_apply_eq.mpr (forget_equate a b)

theorem ordered_map (g : P ⟶ Q) (a b : Side p P i) :
    ((ordered J p).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Q).injective (Institution.map_expand (binaryOrdered J) (equations p) g _)

theorem ordered_reduct (g : P ⟶ Q) :
    ((ordered J p).map g).mod = ((Native.Ordered.orderedRegionInst J).map g).mod := rfl

theorem sat_ordered (M : ((ordered J p).obj P).Mod) (a b : Side p P i) :
    ((ordered J p).obj P).Sat M (equate a b) ↔
      ((Institution.orderedRegionInst J p).obj P).Sat M (a.term.equate b.term) :=
  iff_of_eq (congrArg ((Native.Ordered.orderedRegionInst J).obj P |>.Sat M) (forget_equate a b))

end
end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
