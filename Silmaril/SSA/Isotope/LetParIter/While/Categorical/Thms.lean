module

public import Silmaril.SSA.Isotope.LetParIter.While.Equations.Thms
public import Silmaril.SSA.Isotope.LetParIter.Categorical.Agreement.Thms
public import Silmaril.SSA.Isotope.LetParIter.Categorical.Soundness.Thms

/-! # Categorical interpretations of the two WHILE lowerings -/

public section

namespace Silmaril.Isotope.LetParIter.While

open CategoryTheory CategoryTheory.Limits Silmaril.Semantics.While.Syntax
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

universe u v u₁ u₂ v₁ v₂

variable {A : Type u} {G : Type v}

section Freyd

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel Code V) [InstructionModel J M (Instr A G)]

/-- Categorical one-step expansion is independent of parallel structure. -/
theorem categorical_unfold (b : G) (c : Cmd A G) :
    LetIter.Semantics.Categorical.denote J M (lower (.whileDo b c) .nil).2 =
      LetIter.Semantics.Categorical.denote J M (unroll b c .nil).2 :=
  LetIter.Semantics.Categorical.denote_iter_fixpoint J M .unit
    (nativeStep b (lower c (.snoc (.snoc .nil unit) unit))).2

theorem categorical_sound [FreydCategory.CentralUnit J]
    (coherent : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M (Instr A G))
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    {c d : Cmd A G}
    (h : LetIter.LocallyNameless.Equiv false Closed .nil (lower c .nil).1 (lower d .nil).1 unit) :
    LetIter.Semantics.Categorical.denote J M (lower c .nil).2 =
      LetIter.Semantics.Categorical.denote J M (lower d .nil).2 :=
  LetIter.Semantics.Categorical.denote_equiv_of_coherent_shared_tensor J M coherent shared
    (fun _ hp => Bool.noConfusion (show true = false from hp)) h _ _

variable [∀ X Y : C, Preorder (X ⟶ Y)] (P : FreydCategory.OrderedParallel J)

theorem categorical_toPar (c : Cmd A G) :
    Categorical.denote J P M (lowerPar c.toPar .nil).2 =
      LetIter.Semantics.Categorical.denote J M (lower c .nil).2 := by
  rw [lower_toPar]
  exact Categorical.denote_embed J P M (lower c .nil).2

/-- Unfolding is valid even if the effectful guard precedes a fork. -/
theorem categoricalPar_unfold (b : G) (c : PCmd A G) :
    Categorical.denote J P M (lowerPar (.whileDo b c) .nil).2 =
      Categorical.denote J P M (unrollPar b c .nil).2 :=
  Categorical.iterFixpoint_sound J P M .unit
    (mixedStep b (lowerPar c (.snoc (.snoc .nil unit) unit))).2

theorem categoricalPar_sound (L : Categorical.Laws J P) (central : Categorical.CentralDiagonal J)
    (native : Categorical.FixedNativeSound (ν := Empty) (Φ := Instr A G) J P M false)
    {c d : PCmd A G} (h : LetParIter.Equiv false Closed (lowerPar c .nil).2 (lowerPar d .nil).2) :
    Categorical.denote J P M (lowerPar c .nil).2 = Categorical.denote J P M (lowerPar d .nil).2 :=
  Categorical.sound_of_native (Φ := Instr A G) (pe := false) J P M L central
    (fun _ hp => Bool.noConfusion (show true = false from hp)) native h

end Freyd

section Kleisli

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m]
  [Elgot.LawfulElgotMonad m] (a : A → m Unit) (g : G → m Test)

/-- Agreement at the unique closed input, with no order or parallel structure. -/
theorem kleisli_correct (c : Cmd A G) :
    (LetIter.Semantics.Categorical.denoteOfType Value (model a g) (lower c .nil).2).of ((), ()) =
      eval a g c :=
  (LetIter.Semantics.Categorical.denoteOfType_eq Value (model a g) (lower c .nil).2 () ()).trans
    (lower_correct a g .nil _ _ c)

theorem kleisli_unfold (b : G) (c : Cmd A G) :
    LetIter.Semantics.Categorical.denoteOfType Value (model a g) (lower (.whileDo b c) .nil).2 =
      LetIter.Semantics.Categorical.denoteOfType Value (model a g)
        (lower (.ite b (.seq c (.whileDo b c)) .skip) .nil).2 := by
  ext ⟨⟨⟩, ⟨⟩⟩
  exact (kleisli_correct a g _).trans ((eval_unfold a g b c).trans (kleisli_correct a g _).symm)

variable [∀ X Y : Kleisli (ofTypeMonad m), Preorder (X ⟶ Y)]
  (P : FreydCategory.OrderedParallel (Kleisli.Adjunction.toKleisli (ofTypeMonad m)))

/-- The induced pairing fixes the meaning of every nested fork. -/
theorem kleisliPar_correct (c : PCmd A G) :
    (Categorical.denoteOfType Value (model a g) P (lowerPar c .nil).2).of ((), ()) =
      evalPar a g (Categorical.pairingOfType P).pair c :=
  (Categorical.denoteOfType_eq Value (model a g) P (lowerPar c .nil).2 () ()).trans
    (lowerPar_correct a g _ .nil _ _ c)

/-- In Kleisli the expansion can also be written entirely in WHILE syntax. -/
theorem kleisliPar_unfold (b : G) (c : PCmd A G) :
    Categorical.denoteOfType Value (model a g) P (lowerPar (.whileDo b c) .nil).2 =
      Categorical.denoteOfType Value (model a g) P
        (lowerPar (.ite b (.seq c (.whileDo b c)) .skip) .nil).2 := by
  ext ⟨⟨⟩, ⟨⟩⟩
  exact (kleisliPar_correct a g P _).trans
    ((evalPar_unfold a g _ b c).trans (kleisliPar_correct a g P _).symm)

/-- In this specialization generated soundness follows through the monadic
comparison, without extra categorical diagrams. -/
theorem kleisliPar_sound {c d : PCmd A G}
    (h : LetParIter.Equiv false Closed (lowerPar c .nil).2 (lowerPar d .nil).2) :
    Categorical.denoteOfType Value (model a g) P (lowerPar c .nil).2 =
      Categorical.denoteOfType Value (model a g) P (lowerPar d .nil).2 := by
  ext ⟨⟨⟩, ⟨⟩⟩
  exact (kleisliPar_correct a g P c).trans
    ((evalPar_sound a g (Categorical.pairingOfType P) h).trans (kleisliPar_correct a g P d).symm)

end Kleisli
end Silmaril.Isotope.LetParIter.While
