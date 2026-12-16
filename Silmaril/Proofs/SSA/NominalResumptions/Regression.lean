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
