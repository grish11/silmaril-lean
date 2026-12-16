module

public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Coproducts of Eilenberg–Moore algebras

Generalize the joint-generators argument in StrongIndexed from a pair
of algebras to an arbitrary family, without any strength assumption.
-/

public section

namespace Silmaril.Proofs.SSA.HigherEEC.AlgebraSums

open CategoryTheory Limits
universe u v w
variable {C : Type u} [Category.{v} C] {T : CategoryTheory.Monad C}
  [HasCoproducts.{w} C] {J : Type w} (P : J → T.Algebra) {Q : T.Algebra}

noncomputable section

private abbrev carrier := fun i => (P i).A
private abbrev terms := fun i => T.obj (P i).A
private abbrev gens := T.free.obj (∐ carrier P)
private abbrev rels := T.free.obj (∐ terms P)

private def byAct : rels P ⟶ gens P :=
  T.free.map (Sigma.desc fun i => (P i).a ≫ Sigma.ι (carrier P) i)

private def byMap : rels P ⟶ gens P :=
  (T.adj.homEquiv _ _).symm (Sigma.desc fun i => T.map (Sigma.ι (carrier P) i))

private abbrev restrict (f : gens P ⟶ Q) (i : J) :=
  Sigma.ι (carrier P) i ≫ T.adj.homEquiv _ _ f

private theorem equations (f : gens P ⟶ Q) :
    byAct P ≫ f = byMap P ≫ f ↔
      ∀ i, T.map (restrict P f i) ≫ Q.a = (P i).a ≫ restrict P f i := by
  have hf : T.map (T.adj.homEquiv _ Q f) ≫ Q.a = f.f := by
    have h := (T.adj.homEquiv _ Q).symm_apply_apply f
    rw [Adjunction.homEquiv_counit, Monad.adj_counit] at h
    exact congrArg Monad.Algebra.Hom.f h
  simp only [restrict, Functor.map_comp, Category.assoc, hf]
  rw [← (T.adj.homEquiv _ Q).injective.eq_iff, byAct, byMap,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  constructor
  · intro h i
    simpa using congrArg (Sigma.ι (terms P) i ≫ ·) h.symm
  · intro h
    apply Sigma.hom_ext
    intro i
    simpa using (h i).symm

variable [HasCoequalizers T.Algebra]

private abbrev joint := coequalizer (byAct P) (byMap P)
private abbrev π := coequalizer.π (byAct P) (byMap P)

private def leg (i : J) : P i ⟶ joint P :=
  ⟨restrict P (π P) i, (equations P _).mp (coequalizer.condition ..) i⟩

private def join (s : Cofan P) : joint P ⟶ s.pt :=
  coequalizer.desc ((T.adj.homEquiv _ _).symm (Sigma.desc fun i => (s.inj i).f))
    ((equations P _).mpr (fun i => by
      simp only [restrict, Equiv.apply_symm_apply, Sigma.ι_comp_desc]
      exact (s.inj i).h))

private theorem restrict_proj (f : joint P ⟶ Q) (i : J) :
    restrict P (π P ≫ f) i = (leg P i ≫ f).f := by
  rw [restrict, Adjunction.homEquiv_naturality_right, ← Category.assoc]
  rfl

private def universal : IsColimit (Cofan.mk (joint P) (leg P)) := by
  refine Cofan.IsColimit.mk _ (join P) ?_ ?_
  · intro s i
    apply Monad.Algebra.Hom.ext
    change (leg P i ≫ join P s).f = _
    rw [← restrict_proj, join, coequalizer.π_desc, restrict, Equiv.apply_symm_apply, Sigma.ι_comp_desc]
  · intro s m hm
    apply coequalizer.hom_ext
    apply (T.adj.homEquiv _ _).injective
    rw [join, coequalizer.π_desc, Equiv.apply_symm_apply]
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc]
    exact (restrict_proj P m i).trans (congrArg Monad.Algebra.Hom.f (hm i))

theorem coproducts : HasCoproducts.{w} T.Algebra :=
  hasCoproducts_of_colimit_cofans (fun P => Cofan.mk (joint P) (leg P)) (fun P => universal P)

end
end Silmaril.Proofs.SSA.HigherEEC.AlgebraSums
