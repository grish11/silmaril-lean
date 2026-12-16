module

public import Silmaril.SSA.NominalResumptions.Names
public import Silmaril.SSA.ResumptionModel.Obstruction.Thms

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Early

variable {A : Type} [DecidableEq A] [Infinite A] {H : NomSet A}
  (fit : Compatibility H) (fixed : Bool)

/-- A bound depending on the result type includes every possible event. -/
abbrev AllCodes (H X : NomSet A) :=
  (List H.carrier ⊕ InfiniteWord H) ⊕ (Slot H × Res A (X.carrier × H.carrier))

/-- No uniform bound. The quantification over small types occurs
only in the predicate, so the carrier itself remains small. -/
def AllFamilies (X : NomSet A) :=
  {s : (frames fit Empty fixed).Data X // ∃ K : Type, (frames fit K fixed).Legal s}

open scoped Pointwise

instance {X : NomSet A} : Nominal A (AllFamilies fit fixed X) where
  smul π s := ⟨π • s.val, s.property.imp fun K h => (frames fit K fixed).legal_rename π h⟩
  one_smul s := Subtype.ext (one_smul _ s.val)
  mul_smul π σ s := Subtype.ext (mul_smul π σ s.val)
  exists_supports s := by
    obtain ⟨_, hs⟩ := s.property
    obtain ⟨t, ht⟩ := hs.named
    exact ⟨t, fun π h => Subtype.ext (ht π h)⟩

/-- Union of the bounded early carriers with the same direct image on exits. -/
@[implicit_reducible] def unrestricted : NomSet A ⥤ NomSet A where
  obj X := nominalSet A (AllFamilies fit fixed X)
  map f :=
    { toFun s := ⟨(frames fit Empty fixed).push f s.val,
        s.property.imp fun K h => (frames fit K fixed).legal_push f h⟩
      map_smul π s := Subtype.ext ((frames fit Empty fixed).push_rename f π s.val)
      map_fp _ := rfl }
  map_id _ := Hom.ext fun s => Subtype.ext ((frames fit Empty fixed).push_id s.val)
  map_comp f g := Hom.ext fun s => Subtype.ext ((frames fit Empty fixed).push_comp f g s.val)

/-- The unit part of a separation algebra fits every frame.
Only these two compatibility facts and invariance are used. -/
structure Neutral (p : H) : Prop where
  invariant (π : FinPerm A) : π • p = p
  before (g : H) : fit.fits p g
  after (g : H) : fit.after (Res.mk ∅ p) g

end Early

end Silmaril.SSA.NominalResumptions
