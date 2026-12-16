module
import Silmaril.SSA.NominalResumptions.Thms

open Silmaril.SSA.HeapSlice Silmaril.SSA.NominalResumptions
open CategoryTheory Limits

variable {A : Type} [DecidableEq A] [Infinite A] (H Fml X : NomSet A)
  (fit : Early.Compatibility H) (S : SSA.ActSig.{0})

example : ((Early.frames fit (Early.Code A H S) true).layer Fml X).IsAccessible.{0} :=
  (Early.accessible fit _ true).2 Fml X

example : HasTerminal
    (Endofunctor.Coalgebra ((Early.frames fit (Early.Code A H S) false).layer Fml X)) :=
  Early.final fit _ false Fml X

example (f : nominalSet A A ⟶ (Early.frames fit ℕ true).functor.obj (nominalSet A A)) :
    ¬ Function.Injective f :=
  (Early.frames fit ℕ true).no_injective_atom_return rfl f

example (e : Unit) (seq : Unit → Unit → Unit)
    (read : Unit → Silmaril.SSA.SegmentCoverage.OneFrame Unit)
    (hr : read e = Silmaril.SSA.SegmentCoverage.ret ())
    (hb : ∀ m, read (seq e m) = Silmaril.SSA.SegmentCoverage.bind (read e) (fun _ => read m)) :
    ¬ (∀ s, Silmaril.SSA.SegmentCoverage.Conditions s → CountableData s → ∃ m, read m = s) :=
  no_bounded_base e seq read (fun _ => Subsingleton.elim _ _) hr hb

example (T : Total A) (j : T.obj.monad.toFunctor ⟶ (Early.frames fit ℕ false).functor)
    (inj : ∀ Y, Function.Injective (j.app Y)) : HasBinaryCoproduct T (free Fml) :=
  ((Early.frames fit ℕ false).display.pull j inj).hasBinaryCoproduct Fml

example (M : Total A) (σ : nodes Fml ⟶ (underlying A).obj M) :
    ∃! k : free Fml ⟶ M, generator Fml ≫ (underlying A).map k = σ :=
  freeOn Fml M σ

noncomputable example (T : Total A) (d : Display T.obj.monad.toFunctor) :
    IsColimit (BinaryCofan.mk (embed (d.resumptions Fml)) (insertNodes (d.resumptions Fml))) :=
  coproduct (d.resumptions Fml)

example : HasBinaryCoproduct (partiality ℕ) (free (one ℕ)) :=
  (partialityDisplay ℕ).hasBinaryCoproduct (one ℕ)

example : insertNodes (freeResumptions Fml) = 𝟙 (free Fml) :=
  (freeOn Fml (free Fml) (generator Fml)).unique (generator_insertNodes _) (by simp)

example (F : NomSet A ⥤ NomSet A) [F.IsAccessible.{0}] :
    HasTerminal (Endofunctor.Coalgebra F) :=
  accessible_hasTerminal F

example (K : Type) (fixed : Bool) :
    HasTerminal (Endofunctor.Coalgebra ((Early.frames fit K fixed).layer Fml X)) :=
  haveI := (Early.accessible fit K fixed).2 Fml X
  accessible_hasTerminal _

example (T : Total A) [T.obj.monad.toFunctor.IsAccessible.{0}] :
    HasBinaryCoproduct T (free Fml) :=
  accessible_hasBinaryCoproduct Fml T

example (K : Type) (h : H) (M : CategoryTheory.Monad (NomSet A))
    (e : M.toFunctor ≅ (Early.frames fit K true).functor) : ¬ PairsAtoms A M :=
  Early.base_no_pairing M fit K h e

example (h : H) (K : Type) (M : CategoryTheory.Monad (NomSet A))
    (C : Endofunctor.Coalgebra ((Early.frames fit K true).layer Fml (atoms A)))
    (c : IsTerminal C) (e : M.obj (atoms A) ≅ C.V) : ¬ PairsAtoms A M :=
  Early.resumption_no_pairing M fit K h Fml C c e

example : PairsAtoms ℕ (partiality ℕ).obj.monad :=
  partiality_pairsAtoms

example (h : H) : Nontrivial ((Early.frames fit Empty true).functor.obj X).carrier :=
  Early.fixed_nontrivial fit Empty h X

example {p : H} (hp : Early.Neutral fit p) (fixed : Bool) :
    ¬ HasTerminal (Endofunctor.Coalgebra (heads Fml X ⋙ Early.unrestricted fit fixed)) :=
  Early.unrestricted_no_final hp fixed Fml X

example (fixed : Bool) :
    ¬ (Early.unrestricted (H := one ℕ) ⟨fun _ _ => True, fun _ _ => True⟩ fixed).IsAccessible.{0} :=
  Early.unrestricted_not_accessible (p := ()) ⟨fun _ => rfl, fun _ => trivial, fun _ => trivial⟩ fixed

example {p : H} (hp : Early.Neutral fit p) :
    ¬ (∀ Y, Function.Surjective ((Early.inclusion fit false (Early.Code A H S)).app Y)) :=
  Early.no_uniform_bound hp false _

example {p : H} (hp : Early.Neutral fit p) :
    ¬ HasTerminal (Endofunctor.Coalgebra (heads (empty A) (empty A) ⋙ Early.unrestricted fit true)) :=
  Early.unrestricted_no_final hp true _ _
