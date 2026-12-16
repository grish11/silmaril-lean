module

public import Silmaril.SSA.HeapLocal.Quotient.Thms

import Silmaril.Proofs.SSA.HeapLocal.Coequalizer

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra.Equations

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y : Alg A H b} {U V W : Family A H} (E : Equations X)

theorem action_unit : (HeapLocal.unit b E.family).comp E.action = Hom.id E.family :=
  Proofs.action_unit E

theorem action_assoc :
    (extend (Hom.id (T b E.family))).comp E.action = (map b E.action).comp E.action :=
  Proofs.action_assoc E

theorem lift_linear (f : X ⟶ Y) (h : E.Models f) :
    (map b (E.lift f h)).comp (act Y) = E.action.comp (E.lift f h) :=
  Proofs.lift_linear E f h

/-- Imposing arbitrary same-footprint equations gives a genuine heap algebra. -/
noncomputable def quotient : Alg A H b :=
  ⟨E.family, E.action, E.action_unit, E.action_assoc⟩

noncomputable def projection : X ⟶ E.quotient := ⟨E.proj, E.action_proj⟩

noncomputable def desc (f : X ⟶ Y) (h : E.Models f) : E.quotient ⟶ Y :=
  ⟨E.lift f h, E.lift_linear f h⟩

theorem projection_models : E.Models E.projection := fun _ _ h => E.sound h

theorem fac (f : X ⟶ Y) (h : E.Models f) : E.projection ≫ E.desc f h = f :=
  hom_ext (E.proj_lift f h)

theorem ext {f g : E.quotient ⟶ Y} (h : E.projection ≫ f = E.projection ≫ g) : f = g := by
  refine hom_ext (Hom.ext fun q => ?_)
  obtain ⟨u, rfl⟩ := E.proj_surj q
  exact app_eq (congrArg underlying h) u

end Silmaril.SSA.HeapLocal.Algebra.Equations

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory Limits
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z : Alg A H b}

instance : HasEqualizers (Alg A H b) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget A H b)

def parallelEquations (f g : X ⟶ Y) : Equations Y where
  rel u v := ∃ x, underlying f x = u ∧ underlying g x = v
  fp := fun ⟨x, e, d⟩ => by rw [← e, ← d, Hom.map_fp, Hom.map_fp]

theorem models_iff (f g : X ⟶ Y) (k : Y ⟶ Z) :
    (parallelEquations f g).Models k ↔ f ≫ k = g ≫ k :=
  ⟨fun h => hom_ext (Hom.ext fun x => h _ _ ⟨x, rfl, rfl⟩),
    fun h _ _ ⟨x, e, d⟩ => by rw [← e, ← d]; exact app_eq (congrArg underlying h) x⟩

noncomputable def cofork (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (parallelEquations f g).projection ((models_iff f g _).mp (parallelEquations f g).projection_models)

noncomputable def coforkColimit (f g : X ⟶ Y) : IsColimit (cofork f g) :=
  Cofork.IsColimit.mk _ (fun s => (parallelEquations f g).desc s.π ((models_iff _ _ _).mpr s.condition))
    (fun s => (parallelEquations f g).fac s.π _)
    (fun s _ he => (parallelEquations f g).ext (he.trans ((parallelEquations f g).fac s.π _).symm))

/-- All parallel pairs admit coequalizers, including reflexive ones. -/
instance : HasCoequalizers (Alg A H b) := by
  let {X Y : Alg A H b} {f g : X ⟶ Y} : HasColimit (parallelPair f g) :=
    ⟨⟨cofork f g, coforkColimit f g⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair _

end Silmaril.SSA.HeapLocal.Algebra
