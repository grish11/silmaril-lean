module

public import Silmaril.SSA.SequentialFoundations.Action.Thms
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Chosen sums and left action in the ordinary Freyd category

New Silmaril comparison for Neel Krishnaswami, *ssa-v2*,
notes/proofs.md §§1.1–1.4. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

def valueCofan (A B : V) : BinaryCofan A B :=
  BinaryCofan.mk (Distributive.inl A B) (Distributive.inr A B)

def valueColimit (A B : V) : IsColimit (valueCofan A B) :=
  BinaryCofan.IsColimit.mk _ Distributive.desc Distributive.inl_desc Distributive.inr_desc
    (fun f g _ hl hr => Distributive.desc_ext
      (hl.trans (Distributive.inl_desc f g).symm) (hr.trans (Distributive.inr_desc f g).symm))

def valueInitial : IsInitial (𝟘_ V) :=
  IsInitial.ofUniqueHom Distributive.fromZero (fun _ f => Distributive.zero_ext f _)

/-- Local in applications to avoid changing the value category's global instances. -/
theorem valueSums : HasFiniteCoproducts V :=
  have : ∀ A B : V, HasColimit (pair A B) := fun A B => ⟨⟨⟨_, valueColimit A B⟩⟩⟩
  have := hasBinaryCoproducts_of_hasColimit_pair V
  have := (valueInitial (V := V)).hasInitial
  hasFiniteCoproducts_of_has_binary_and_initial

variable (F : Freyd.{w} V)

def computationCofan (A B : V) : BinaryCofan ((includePure F).obj A) ((includePure F).obj B) :=
  BinaryCofan.mk ((includePure F).map (Distributive.inl A B))
    ((includePure F).map (Distributive.inr A B))

def computationColimit (A B : V) : IsColimit (computationCofan F A B) :=
  BinaryCofan.IsColimit.mk _ F.copair F.inl_copair F.inr_copair
    (fun f g _ hl hr => F.copair_ext
      (hl.trans (F.inl_copair f g).symm) (hr.trans (F.inr_copair f g).symm))

def computationInitial : IsInitial ((includePure F).obj (𝟘_ V)) :=
  IsInitial.ofUniqueHom (fun X => F.J (Distributive.fromZero X.val)) (fun _ f => F.zero_ext f _)

instance : HasFiniteCoproducts (Computation F) :=
  have : ∀ A B : Computation F, HasColimit (pair A B) :=
    fun A B => ⟨⟨⟨_, computationColimit F A.val B.val⟩⟩⟩
  have := hasBinaryCoproducts_of_hasColimit_pair (Computation F)
  have := (computationInitial F).hasInitial
  hasFiniteCoproducts_of_has_binary_and_initial

/-- The canonical comparison sends the chosen pure injections to the global ones. -/
noncomputable def sumIso (A B : V) :
    (includePure F).obj (A ⊕ₒ B) ≅ (includePure F).obj A ⨿ (includePure F).obj B :=
  (computationColimit F A B).coconePointUniqueUpToIso (colimit.isColimit _)

/-- Tensoring on the left is a functor even for noncommuting effects. -/
def leftAction (Γ : V) : Computation F ⥤ Computation F where
  obj A := ⟨Γ ⊗ A.val⟩
  map f := F.act Γ f
  map_id A := by change F.act Γ (F.J (𝟙 A.val)) = _; rw [F.act_J, whiskerLeft_id]; rfl
  map_comp f g := F.act_comp Γ f g

end SSA.SequentialFoundations
