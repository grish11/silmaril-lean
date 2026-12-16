module

public import Silmaril.SSA.HeapLocal.Quotient.Defs

import Silmaril.Proofs.SSA.HeapLocal.Quotient

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y : Alg A H b} {U V : Family A H}

/-- Surjectivity lifts through restriction. A lift of a value has exactly the same footprint. -/
theorem map_surj (f : Hom U V) (h : Function.Surjective f) : Function.Surjective (map b f) :=
  Proofs.map_surj f h

/-- The action respects the entire intersection of kernels. -/
theorem action_respects (E : Equations X) (u v : T b X.A)
    (e : map b E.proj u = map b E.proj v) : E.proj (act X u) = E.proj (act X v) :=
  Proofs.action_respects E u v e

namespace Equations

variable (E : Equations X)

theorem Tproj_surj : Function.Surjective (map b E.proj) := map_surj E.proj E.proj_surj

noncomputable def repr (q : T b E.family) : T b X.A := (E.Tproj_surj q).choose

theorem repr_eq (q : T b E.family) : map b E.proj (E.repr q) = q := (E.Tproj_surj q).choose_spec

/-- Interpret an arbitrary lift and take its class. -/
noncomputable def action : Hom (T b E.family) E.family where
  toFun q := E.proj (act X (E.repr q))
  map_fp q := by
    rw [E.proj.map_fp, (act X).map_fp, ← (map b E.proj).map_fp, E.repr_eq]
  map_smul π q := by
    rw [← E.proj.map_smul, ← (act X).map_smul]
    exact action_respects E _ _ (by rw [E.repr_eq, (map b E.proj).map_smul, E.repr_eq])

theorem action_proj : (map b E.proj).comp E.action = (act X).comp E.proj :=
  Hom.ext fun u => action_respects E _ u (E.repr_eq _)

end Equations
end Silmaril.SSA.HeapLocal.Algebra
