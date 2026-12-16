module

public import Silmaril.SSA.NominalResumptions.Covers

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Endofunctor
variable {A : Type} {F : NomSet A ⥤ NomSet A} (B : CoalgebraCover F)

-- The universe of *all* coalgebras occurs only under an existential
-- quantifier. We quotient a small sum of pointed models.
private abbrev Point := Σ i, (B.model i).V.carrier

private def Meets (p q : Point B) : Prop :=
  ∃ (C : Coalgebra F) (f : B.model p.1 ⟶ C) (g : B.model q.1 ⟶ C), f.f p.2 = g.f q.2

private def Behavior := Quot (Meets B)

private def tag (i : B.Index) (x : (B.model i).V) : Behavior B :=
  Quot.mk _ ⟨i, x⟩

private def act (π : FinPerm A) : Behavior B → Behavior B :=
  Quot.lift (fun p => tag B p.1 (π • p.2)) fun _ _ ⟨C, f, g, e⟩ =>
    Quot.sound ⟨C, f, g, by rw [Hom.map_smul, Hom.map_smul, e]⟩

private instance : Nominal A (Behavior B) where
  smul := act B
  one_smul z := Quot.inductionOn z fun p => congrArg (tag B p.1) (one_smul _ p.2)
  mul_smul π σ z := Quot.inductionOn z fun p => congrArg (tag B p.1) (mul_smul π σ p.2)
  exists_supports z := Quot.inductionOn z fun p => by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) p.2
    exact ⟨s, fun π h => congrArg (tag B p.1) (hs π h)⟩

private abbrev carrier := nominalSet A (Behavior B)

private theorem has_tag (C : Coalgebra F) (x : C.V) :
    ∃ z : Behavior B, ∀ i (f : B.model i ⟶ C) y, f.f y = x → z = tag B i y := by
  obtain ⟨i, f, y, hy⟩ := B.covers C x
  exact ⟨tag B i y, fun _ g _ e => Quot.sound ⟨C, f, g, hy.trans e.symm⟩⟩

private noncomputable def readState (C : Coalgebra F) (x : C.V) : Behavior B :=
  (has_tag B C x).choose

private theorem read_tag {C : Coalgebra F} {i : B.Index} (f : B.model i ⟶ C) (y : (B.model i).V) :
    readState B C (f.f y) = tag B i y :=
  (has_tag B C _).choose_spec _ f y rfl

private noncomputable def trace (C : Coalgebra F) : C.V ⟶ carrier B where
  toFun := readState B C
  map_fp _ := rfl
  map_smul π x := by
    obtain ⟨i, f, y, rfl⟩ := B.covers C x
    rw [← Hom.map_smul, read_tag, read_tag]
    rfl

private theorem trace_comp {C D : Coalgebra F} (f : C ⟶ D) :
    f.f ≫ trace B D = trace B C := by
  apply Hom.ext
  intro x
  obtain ⟨i, g, y, rfl⟩ := B.covers C x
  exact (read_tag B (g ≫ f) y).trans (read_tag B g y).symm

private noncomputable def oneStep (C : Coalgebra F) : C.V ⟶ F.obj (carrier B) :=
  C.str ≫ F.map (trace B C)

private theorem oneStep_comp {C D : Coalgebra F} (f : C ⟶ D) :
    f.f ≫ oneStep B D = oneStep B C := by
  rw [oneStep, ← Category.assoc, ← f.h, Category.assoc, ← F.map_comp, trace_comp, oneStep]

private noncomputable def out : carrier B ⟶ F.obj (carrier B) where
  toFun := Quot.lift (fun p => oneStep B (B.model p.1) p.2) fun p q ⟨C, f, g, e⟩ =>
    (HeapSlice.congr_apply (oneStep_comp B f) p.2).symm.trans
      ((congrArg (oneStep B C).toFun e).trans (HeapSlice.congr_apply (oneStep_comp B g) q.2))
  map_smul π z := Quot.inductionOn z fun p => Hom.map_smul (oneStep B (B.model p.1)) π p.2
  map_fp _ := rfl

private noncomputable def target : Coalgebra F := ⟨carrier B, out B⟩

private noncomputable def unfold (C : Coalgebra F) : C ⟶ target B where
  f := trace B C
  h := by
    apply Hom.ext
    intro x
    obtain ⟨i, f, y, rfl⟩ := B.covers C x
    change oneStep B C (f.f y) = out B (readState B C (f.f y))
    rw [read_tag]
    exact HeapSlice.congr_apply (oneStep_comp B f) y

private theorem trace_self : trace B (target B) = 𝟙 _ := by
  apply Hom.ext
  intro z
  induction z using Quot.inductionOn with
  | _ p =>
    have e := read_tag B (unfold B (B.model p.1)) p.2
    change readState B (target B) (readState B (B.model p.1) p.2) = tag B p.1 p.2 at e
    have h : readState B (B.model p.1) p.2 = tag B p.1 p.2 := read_tag B (𝟙 _) p.2
    rw [h] at e
    exact e

include B in
theorem hasTerminal_of_cover : HasTerminal (Coalgebra F) := by
  refine (IsTerminal.ofUniqueHom (unfold B) fun C f => Coalgebra.Hom.ext ?_).hasTerminal
  have h := trace_comp B f
  rw [trace_self] at h
  exact h

end Proofs
end Silmaril.SSA.NominalResumptions
