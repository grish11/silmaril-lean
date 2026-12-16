module

public import Silmaril.SSA.NominalResumptions.Tests
public import Silmaril.SSA.NominalResumptions.Rank
import Silmaril.Proofs.SSA.NominalResumptions.Tests

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel
namespace Frames
variable {A : Type} [DecidableEq A] [Infinite A] (D : Frames A) {X Y : NomSet A}

theorem read_injective : Function.Injective (D.read (X := X)) :=
  Proofs.read_injective D

theorem read_natural (f : X ⟶ Y) (s : D.Segment X) (t : D.profile.I) :
    D.read (D.functor.map f s) t = mapObs (arrow f) (D.read s t) :=
  Proofs.read_natural D f s t

theorem read_bound (s : D.Segment X) (t : D.profile.I) : Bounded D.K (D.read s t).ex :=
  Proofs.read_bound D s t

def display : Display D.functor where
  tests := D.profile
  read := D.read
  injective h := D.read_injective h
  natural := D.read_natural
  bound := D.read_bound

/-- Genuine terminal coalgebra for the bounded frame-family endofunctor,
independent of any sequencing or iteration laws. -/
theorem layer_final (Fml X : NomSet A) : HasTerminal (Endofunctor.Coalgebra (D.layer Fml X)) :=
  (D.display.encoding Fml X).hasTerminal

end Frames

end Silmaril.SSA.NominalResumptions
