module

public import Silmaril.SSA.HeapAccessible.Presentable.Thms
public import Silmaril.SSA.HeapSlice.Over
public import Silmaril.SSA.HeapSlice.Subsets
public import Silmaril.SSA.ResumptionModel.Final.Thms

/-!
# Bounded functors on nominal sets

New Silmaril comparison for **Neel Krishnaswami**, *ssa-v2*,
`notes/lab-assertions-monad.md` §3. See `NOTICES/KrishnaswamiSSA`.
We use the existing nominal slice over a singleton. Its objects have
small carriers and its arrows are equivariant functions.
-/

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable {A : Type} {X Y : NomSet A}

def arrow (f : X ⟶ Y) : ResumptionModel.Arrow A X Y :=
  ⟨f, Hom.map_smul f⟩

def asHom (f : ResumptionModel.Arrow A X Y) : X ⟶ Y :=
  ⟨f, f.map_smul, fun _ => Subsingleton.elim _ _⟩

/-- Two elements can be produced from a common small source. This is a
bound on the number of input values, distinct from support by atoms. -/
def SmallInputs (F : NomSet A ⥤ NomSet A) (κ : Cardinal) : Prop :=
  ∀ X (x y : F.obj X), ∃ (U : NomSet A) (_ : HasCardinalLT U.carrier κ) (f : U ⟶ X),
    x ∈ Set.range (F.map f) ∧ y ∈ Set.range (F.map f)

/-- Preserving injections lets us test equality on the image of an input. -/
def KeepsInjections (F : NomSet A ⥤ NomSet A) : Prop :=
  ∀ {X Y} (f : X ⟶ Y), Function.Injective f → Function.Injective (F.map f)

theorem locallyFinitelyPresentable (A : Type) [DecidableEq A] [Infinite A] :
    IsLocallyFinitelyPresentable.{0} (NomSet A) :=
  HeapAccessible.locallyFinitelyPresentable A Unit

variable {κ : Cardinal.{0}} [Fact κ.IsRegular]

/-- An element can be restricted to any invariant subobject containing these inputs. -/
def Uses {X : NomSet A} (F : NomSet A ⥤ NomSet A) (x : F.obj X) {I : Type} (f : I → X) : Prop :=
  ∀ P : Predicate X, (∀ i, P (f i)) → x ∈ Set.range (F.map P.incl)

/-- Equivariant closure of an indexed family of input values. -/
def hull {X : NomSet A} {I : Type} (f : I → X) : Predicate X where
  holds x := ∃ π : FinPerm A, ∃ i, π • f i = x
  rename σ _ h := by
    obtain ⟨π, i, rfl⟩ := h
    exact ⟨σ * π, i, mul_smul _ _ _⟩

theorem hull_small (ha : HasCardinalLT (FinPerm A) κ) {X : NomSet A}
    {I : Type} (hi : HasCardinalLT I κ) (f : I → X) : HasCardinalLT (hull f).Elements κ :=
  (hasCardinalLT_prod (Cardinal.IsRegular.aleph0_le Fact.out) ha hi).of_surjective
    (fun z => ⟨z.1 • f z.2, z.1, z.2, rfl⟩)
    (fun ⟨_, π, i, h⟩ => ⟨(π, i), Subtype.ext h⟩)

end Silmaril.SSA.NominalResumptions
