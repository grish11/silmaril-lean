module

public import Silmaril.SSA.NominalResumptions.Pairing
public import Silmaril.SSA.NominalResumptions.Extensive
import Silmaril.Proofs.SSA.NominalResumptions.Pairing

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Endofunctor
variable {A : Type} [DecidableEq A] (T : CategoryTheory.Monad (NomSet A))

/-- Equivariant equality testing can separate two atoms using two
invariant results. Pairing with a pure atom therefore forces the unit
to separate atoms, even if pairing is required only on pure inputs. -/
theorem injective_atom_unit (hs : PairsAtoms A T) {X : NomSet A} (u v : T.obj X)
    (hu : ∀ π : FinPerm A, π • u = u) (hv : ∀ π : FinPerm A, π • v = v) (hne : u ≠ v) :
    Function.Injective (T.η.app (atoms A)) :=
  Proofs.injective_atom_unit T hs u v hu hv hne

theorem partiality_pairsAtoms : PairsAtoms A (partiality A).obj.monad :=
  ⟨fun a z => z.map (fun b => (a, b)) id, fun _ _ => rfl⟩

namespace Early
variable [Infinite A] {H : NomSet A} (fit : Compatibility H) (K : Type) (h : H)
include h

/-- No exits, divergence or coverage are needed. The all-fault and
the everywhere empty family differ at the given input part. -/
theorem fixed_nontrivial (Y : NomSet A) :
    Nontrivial ((frames fit K true).functor.obj Y).carrier :=
  Proofs.fixed_nontrivial fit K h Y

/-- No choice of monad structure with this carrier at the atoms
can admit cartesian strength. This also allows an isomorphic carrier. -/
theorem fixed_no_pairing {Y : NomSet A} (e : T.obj (atoms A) ≅ (frames fit K true).functor.obj Y) :
    ¬ PairsAtoms A T :=
  Proofs.fixed_no_pairing T fit K h e

theorem base_no_pairing (e : T.toFunctor ≅ (frames fit K true).functor) :
    ¬ PairsAtoms A T :=
  fixed_no_pairing T fit K h (e.app (atoms A))

/-- Lambek's lemma transfers the obstruction to the terminal resumption
itself, independently of its carrier representation or its operations. -/
theorem resumption_no_pairing (Fml : NomSet A)
    (C : Coalgebra ((frames fit K true).layer Fml (atoms A))) (hc : IsTerminal C)
    (e : T.obj (atoms A) ≅ C.V) : ¬ PairsAtoms A T := by
  have := Coalgebra.Terminal.str_isIso hc
  exact fixed_no_pairing T fit K h (e ≪≫ asIso C.str)

end Early

end Silmaril.SSA.NominalResumptions
