module

public import Silmaril.SSA.StrongIndexed.Realization.Thms
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Structural values and an arbitrary computation category

Generalize Neel Krishnaswami's Set model (`lean/SSA/Model/KleisliModel.lean`)
from algebras for a monad on Set to any locally small category with
small products and coproducts. Only the *external* parameters are
duplicated. No cartesian strength on a resource category is used.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA (Model ElgotModel IterOn)
open _root_.SSA.TypeModel (hom_ext' congr_app)

universe u
variable {C : Type (u+1)} [Category.{u} C] [HasProducts.{u} C] [HasCoproducts.{u} C]

local instance : HasProducts.{0} C := has_smallest_products_of_hasProducts (C := C)
local instance : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts (C := C)

/-- The stoup ranges over the objects of C. A map in context Γ is
a Γ-indexed family of actual arrows in C. -/
noncomputable def model (I R : C) : Model (Type u) where
  Obj := C
  hom P Q := P ⟶ Q
  id P := ↾fun _ => 𝟙 P
  comp f g := ↾fun γ => f γ ≫ g γ
  reidx_comp _ _ _ := rfl
  id_comp _ := hom_ext' fun _ => Category.id_comp _
  comp_id _ := hom_ext' fun _ => Category.comp_id _
  assoc _ _ _ := hom_ext' fun _ => Category.assoc _ _ _
  I := I
  R := R
  prod P Q := P ⨯ Q
  pfst _ _ := ↾fun _ => prod.fst
  psnd _ _ := ↾fun _ => prod.snd
  pair f g := ↾fun γ => prod.lift (f γ) (g γ)
  pair_fst _ _ := hom_ext' fun _ => prod.lift_fst _ _
  pair_snd _ _ := hom_ext' fun _ => prod.lift_snd _ _
  pair_ext h k := hom_ext' fun γ => prod.hom_ext (congr_app h γ) (congr_app k γ)
  top := ⊤_ C
  bang P := ↾fun _ => terminal.from P
  top_ext _ _ := hom_ext' fun _ => terminal.hom_ext _ _
  coprod P Q := P ⨿ Q
  cinl _ _ := ↾fun _ => coprod.inl
  cinr _ _ := ↾fun _ => coprod.inr
  copair f g := ↾fun γ => coprod.desc (f γ) (g γ)
  inl_copair _ _ := hom_ext' fun _ => coprod.inl_desc _ _
  inr_copair _ _ := hom_ext' fun _ => coprod.inr_desc _ _
  copair_ext h k := hom_ext' fun γ => coprod.hom_ext (congr_app h γ) (congr_app k γ)
  empty := ⊥_ C
  init P := ↾fun _ => initial.to P
  empty_ext _ _ := hom_ext' fun _ => initial.hom_ext _ _
  pow A Q := ∏ᶜ fun _ : A => Q
  ev A Q := ↾fun a => Pi.π (fun _ : A => Q) a
  cur f := ↾fun γ => Pi.lift fun a => f (γ, a)
  cur_ev f := hom_ext' fun p => Pi.lift_comp_π (fun a => f (p.1, a)) p.2
  pow_ext h := hom_ext' fun γ => Pi.hom_ext _ _ fun a => congr_app h (γ, a)
  cop A P := ∐ fun _ : A => P
  inn A P := ↾fun a => Sigma.ι (fun _ : A => P) a
  cocur f := ↾fun γ => Sigma.desc fun a => f (γ, a)
  inn_cocur f := hom_ext' fun p => Sigma.ι_comp_desc (fun a => f (p.1, a)) p.2
  cop_ext h := hom_ext' fun γ => Sigma.hom_ext _ _ fun a => congr_app h (γ, a)

/-- Use the same iteration in the two independent components. -/
noncomputable def doubled (M : Model (Type u)) (D : IterOn M.Kd) : ElgotModel (Type u) where
  toModel := StrongIndexed.double M
  itD := IterOn.ofEquiv (M.Kd.withIter D) (StrongIndexed.doubleDirect M)
  itL := IterOn.ofEquiv (M.Kd.withIter D) (StrongIndexed.doubleLabel M)

end Silmaril.SSA.HigherEEC.Structural
