module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms

/- Neel Krishnaswami, ssa-v2, lab-assertions.md §§1.4 and 4.10.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom

variable {N : Type} [DecidableEq N]

/-- The vector has the requested length, has distinct entries and avoids
the support of the parameters. Position matters until names are restricted. -/
def Fresh (n : ℕ) (ys : List N) (D : Finset N) : Prop :=
  ys.length = n ∧ ys.Nodup ∧ Disjoint ys.toFinset D

end SSA.VectorTypicality
