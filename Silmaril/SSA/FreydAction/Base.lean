module

public import Silmaril.SSA.FreydAction.RoundTrip

/-! # Using native chosen coproducts on the value side -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory Limits
open scoped MonoidalCategory

universe u v s w

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [HasFiniteCoproducts V] [DistributiveTensor V] {R A B D : V}

/-- Use the inverse of the native left distributor to select a branch. -/
noncomputable def contextCase (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) : R ⊗ (A ⨿ B) ⟶ D :=
  (DistributiveTensor.leftIso R A B).inv ≫ coprod.desc f g

theorem contextCase_inl (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) :
    R ◁ coprod.inl ≫ contextCase f g = f := by
  rw [← DistributiveTensor.inl_leftHom, Category.assoc]
  simp [contextCase, DistributiveTensor.leftIso]

theorem contextCase_inr (f : R ⊗ A ⟶ D) (g : R ⊗ B ⟶ D) :
    R ◁ coprod.inr ≫ contextCase f g = g := by
  rw [← DistributiveTensor.inr_leftHom, Category.assoc]
  simp [contextCase, DistributiveTensor.leftIso]

theorem contextCase_ext {f g : R ⊗ (A ⨿ B) ⟶ D}
    (hl : R ◁ coprod.inl ≫ f = R ◁ coprod.inl ≫ g)
    (hr : R ◁ coprod.inr ≫ f = R ◁ coprod.inr ≫ g) : f = g := by
  apply (cancel_epi (DistributiveTensor.leftHom R A B)).1
  exact coprod.hom_ext (by simpa using hl) (by simpa using hr)

/-- The two injections out of the initial object coincide, so the contextual
coproduct equations imply uniqueness out of its product with any parameter. -/
theorem contextZero_ext (f g : R ⊗ (⊥_ V) ⟶ D) : f = g :=
  (contextCase_inl f g).symm.trans ((congrArg (fun i => R ◁ i ≫ contextCase f g)
    (initial.hom_ext coprod.inl coprod.inr)).trans (contextCase_inr f g))

/-- A local choice only. Never override an existing `SSA.Distributive` instance. -/
@[instance_reducible] noncomputable def nativeBase : Distributive V where
  zero := ⊥_ V
  sum A B := A ⨿ B
  inl _ _ := coprod.inl
  inr _ _ := coprod.inr
  case := contextCase
  inl_case := contextCase_inl
  inr_case := contextCase_inr
  case_ext := contextCase_ext
  abort := CartesianMonoidalCategory.snd _ _ ≫ initial.to _
  abort_ext := contextZero_ext

variable {C : Type s} [Category.{w} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]

/-- For a native distributive Freyd model, preservation is automatic. -/
theorem distributive_iff :
    letI := nativeBase (V := V)
    (∃ F : Freyd.{w} V, Nonempty (Representation J F)) ↔
      FreydCategory.CentralUnit J ∧ CentralTensor J := by
  let := nativeBase (V := V)
  exact (representable_iff J).trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, inferInstance⟩⟩

end SSA.FreydAction
