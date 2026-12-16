module

public import Silmaril.SSA.AssertionSigma.PartialIteration.Thms

/-!
The five strong Elgot equations reduce to Krishnaswami's reachability
laws at each stage. The graph equivalence reflects equality.
-/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance.Proofs

open CategoryTheory MonoidalCategory Opposite _root_.SSA _root_.SSA.Distributive

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) [HasIteration D]
  {A B E : PSh C}

theorem dagger_fix (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) :
    dagger f = f ≫ D.lifting.map (desc (D.lifting.η.app B) (dagger f)) ≫ D.lifting.μ.app B := by
  apply (D.graphEquiv _ _).injective
  rw [graph_dagger, graph_kleisli, graph_desc, graph_eta, graph_dagger]
  exact iterate_fix _

theorem dagger_nat (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) (g : B ⟶ D.lifting.obj E) :
    dagger f ≫ D.lifting.map g ≫ D.lifting.μ.app E =
      dagger (f ≫ D.lifting.map (desc (g ≫ D.lifting.map (inl E A))
        (inr E A ≫ D.lifting.η.app (E ⊕ₒ A))) ≫ D.lifting.μ.app (E ⊕ₒ A)) := by
  apply (D.graphEquiv _ _).injective
  rw [graph_kleisli, graph_dagger, graph_dagger, graph_kleisli, graph_desc,
    graph_postcomp, graph_precomp, graph_eta, comp_id]
  let p := D.graphEquiv _ _ f
  let q := D.graphEquiv _ _ g
  let r := p.comp ((q.comp (D.ofHom (inl E A))).copair (D.ofHom (inr E A)))
  ext i x z
  refine (TypeModel.reach_nat (p.val i) (q.val i) (r.val i) ?_ ?_ x z).symm
  · intro a e
    constructor
    · rintro ⟨y | w, h, k⟩
      · obtain ⟨e', l, he⟩ := k
        exact ⟨y, h, (Sum.inl.inj he).symm ▸ l⟩
      · cases k
    · rintro ⟨y, h, k⟩
      exact ⟨.inl y, h, e, k, rfl⟩
  · intro a a'
    constructor
    · rintro ⟨y | w, h, k⟩
      · obtain ⟨_, _, he⟩ := k
        cases he
      · exact (Sum.inr.inj k).symm ▸ h
    · exact fun h => ⟨.inr a', h, rfl⟩

theorem dagger_codiag (f : A ⟶ D.lifting.obj ((B ⊕ₒ A) ⊕ₒ A)) :
    dagger (f ≫ D.lifting.map (desc (𝟙 (B ⊕ₒ A)) (inr B A))) = dagger (dagger f) := by
  apply (D.graphEquiv _ _).injective
  rw [graph_dagger, graph_postcomp, graph_dagger, graph_dagger]
  let p := D.graphEquiv _ _ f
  let r := p.comp (D.ofHom (desc (𝟙 (B ⊕ₒ A)) (inr B A)))
  ext i x y
  refine TypeModel.reach_codiag (p.val i) (r.val i) ?_ ?_ x y
  · intro a b
    constructor
    · rintro ⟨z | w, h, k⟩
      · exact (show Sum.inl b = z from k).symm ▸ h
      · cases k
    · exact fun h => ⟨.inl (.inl b), h, rfl⟩
  · intro a a'
    constructor
    · rintro ⟨z | w, h, k⟩
      · exact .inl ((show Sum.inr a' = z from k).symm ▸ h)
      · exact .inr ((Sum.inr.inj k).symm ▸ h)
    · rintro (h | h)
      · exact ⟨.inl (.inr a'), h, rfl⟩
      · exact ⟨.inr a', h, rfl⟩

theorem dagger_unif (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) (g : E ⟶ D.lifting.obj (B ⊕ₒ E))
    (h : A ⟶ E) (hyp : f ≫ D.lifting.map (desc (inl B E) (h ≫ inr B E)) = h ≫ g) :
    dagger f = h ≫ dagger g := by
  have eq := congrArg (D.graphEquiv _ _) hyp
  rw [graph_postcomp, graph_precomp] at eq
  apply (D.graphEquiv _ _).injective
  rw [graph_dagger, graph_precomp, graph_dagger]
  let p := D.graphEquiv _ _ f
  let q := D.graphEquiv _ _ g
  let r := p.comp (D.ofHom (desc (inl B E) (h ≫ inr B E)))
  ext i x y
  rw [ofHom_comp_val]
  have e (a : A.obj (op i)) : q.val i (h.app (op i) a) = r.val i a :=
    (ofHom_comp_val h q i a).symm.trans (congrArg (fun s => s.val i a) eq.symm)
  refine TypeModel.reach_unif (p.val i) (q.val i) (h.app (op i)) ?_ ?_ x y
  · intro a b
    rw [e]
    constructor
    · rintro ⟨v | w, k, l⟩
      · exact (Sum.inl.inj l).symm ▸ k
      · cases l
    · exact fun k => ⟨.inl b, k, rfl⟩
  · intro a z
    rw [e]
    constructor
    · rintro ⟨v | w, k, l⟩
      · cases l
      · exact ⟨w, k, Sum.inr.inj l⟩
    · rintro ⟨w, k, rfl⟩
      exact ⟨.inr w, k, rfl⟩

theorem dagger_str (U : PSh C) (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) :
    U ◁ dagger f ≫ D.str U B =
      dagger (U ◁ f ≫ D.str U (B ⊕ₒ A) ≫ D.lifting.map (distl U B A)) := by
  apply (D.graphEquiv _ _).injective
  rw [graph_act, graph_dagger, graph_dagger, ← Category.assoc, graph_postcomp, graph_act]
  let p := D.graphEquiv _ _ f
  let r := (p.act U).comp (D.ofHom (distl U B A))
  ext i ⟨d, x⟩ ⟨e, y⟩
  refine (TypeModel.reach_str (p.val i) (r.val i) ?_ ?_ d x e y).symm
  · intro u a v b
    constructor
    · rintro ⟨⟨w, z | z⟩, ⟨k, l⟩, m⟩
      · have eq : (v, b) = (w, z) := Sum.inl.inj m
        cases eq
        exact ⟨k, l⟩
      · cases m
    · rintro ⟨k, l⟩
      exact ⟨(v, .inl b), ⟨k, l⟩, rfl⟩
  · intro u a v b
    constructor
    · rintro ⟨⟨w, z | z⟩, ⟨k, l⟩, m⟩
      · cases m
      · have eq : (v, b) = (w, z) := Sum.inr.inj m
        cases eq
        exact ⟨k, l⟩
    · rintro ⟨k, l⟩
      exact ⟨(v, .inr b), ⟨k, l⟩, rfl⟩

open CartesianMonoidalCategory

theorem dagger_hat {U : PSh C} (f : U ⊗ A ⟶ D.lifting.obj (B ⊕ₒ A))
    (g : U ⊗ A ⟶ D.lifting.obj (B ⊕ₒ (U ⊗ A)))
    (eq : g = lift (fst U A) f ≫ D.str U (B ⊕ₒ A) ≫
      D.lifting.map (distl U B A ≫ desc (snd U B ≫ inl B (U ⊗ A)) (inr B (U ⊗ A))))
    (i : C) (u : U.obj (op i)) (x : A.obj (op i)) (y : B.obj (op i)) :
    y ∈ (D.graphEquiv _ _ (dagger g)).val i (u, x) ↔
      TypeModel.Rel.Run ((D.graphEquiv _ _ f).val i) u x y := by
  have eg := congrArg (D.graphEquiv _ _) eq
  rw [graph_precomp, graph_postcomp, str, Equiv.apply_symm_apply] at eg
  let p := D.graphEquiv _ _ f
  let r := D.graphEquiv _ _ g
  have e (a : (U ⊗ A).obj (op i)) :
      r.val i a = {z | ∃ w ∈ p.val i a, z = w.elim Sum.inl (fun b => Sum.inr (a.1, b))} := by
    unfold r
    rw [eg, ofHom_comp_val]
    ext z
    constructor
    · rintro ⟨⟨v, b | b⟩, ⟨k, l⟩, m⟩
      · exact ⟨.inl b, l, m⟩
      · change v = a.1 at k
        subst v
        exact ⟨.inr b, l, m⟩
    · rintro ⟨b | b, l, m⟩
      · exact ⟨(a.1, .inl b), ⟨rfl, l⟩, m⟩
      · exact ⟨(a.1, .inr b), ⟨rfl, l⟩, m⟩
  rw [graph_dagger]
  refine TypeModel.reach_hat (p.val i) (r.val i) ?_ ?_ u x y
  · intro a b
    rw [e a]
    constructor
    · rintro ⟨v | w, k, l⟩
      · exact (Sum.inl.inj l).symm ▸ k
      · cases l
    · exact fun k => ⟨.inl b, k, rfl⟩
  · intro d a d' a'
    rw [e (d, a)]
    constructor
    · rintro ⟨v | w, k, l⟩
      · cases l
      · have t : (d', a') = (d, w) := Sum.inr.inj l
        cases t
        exact ⟨rfl, k⟩
    · rintro ⟨rfl, k⟩
      exact ⟨.inr a', k, rfl⟩

omit [HasIteration D] in
theorem empty_of_dagger
    (d : ∀ X Y, (X ⟶ D.lifting.obj (Y ⊕ₒ X)) → (X ⟶ D.lifting.obj Y)) (i : C) :
    D.Open (⊥ : Sieve i) := by
  let f := inr (Distributive.zero (V := PSh C)) (one C) ≫ D.lifting.η.app _
  let p := D.graphEquiv _ _ (d _ _ f)
  have e : p.toPartialGraph.domain (i := i) PUnit.unit = ⊥ := by
    ext j k
    exact ⟨fun ⟨x, _⟩ => x.elim, False.elim⟩
  exact e ▸ p.domain_open PUnit.unit

end Silmaril.SSA.AssertionSigma.Dominance.Proofs
