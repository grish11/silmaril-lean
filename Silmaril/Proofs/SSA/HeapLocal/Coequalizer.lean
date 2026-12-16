module

public import Silmaril.SSA.HeapLocal.Quotient.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Equations.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y : Alg A H b} {U V W : Family A H} (E : Equations X)

omit [DecidableEq A] [Infinite A] [Store A H] in
private theorem cancel {q : Hom U V} (h : Function.Surjective q) {f g : Hom V W}
    (k : q.comp f = q.comp g) : f = g := by
  apply Hom.ext
  intro x
  obtain ⟨u, rfl⟩ := h x
  exact app_eq k u

theorem action_unit : (HeapLocal.unit b E.family).comp E.action = Hom.id E.family := by
  apply cancel E.proj_surj
  have e : E.proj.comp (HeapLocal.unit b E.family) = (HeapLocal.unit b X.A).comp (map b E.proj) :=
    (monadOver A H b).η.naturality E.proj
  rw [← comp_assoc, e, comp_assoc, E.action_proj, ← comp_assoc, Algebra.action_unit]
  rfl

theorem action_assoc :
    (extend (Hom.id (T b E.family))).comp E.action = (map b E.action).comp E.action := by
  apply cancel (map_surj (b := b) _ E.Tproj_surj)
  have e : (map b (map b E.proj)).comp (extend (Hom.id (T b E.family))) =
      (extend (Hom.id (T b X.A))).comp (map b E.proj) := (monadOver A H b).μ.naturality E.proj
  rw [← comp_assoc, e, comp_assoc, E.action_proj, ← comp_assoc, Algebra.action_assoc,
    ← comp_assoc (map b (map b E.proj)), ← map_comp, E.action_proj, map_comp,
    comp_assoc (map b (act X)), comp_assoc (map b (act X)), E.action_proj]

theorem lift_linear (f : X ⟶ Y) (h : E.Models f) :
    (map b (E.lift f h)).comp (act Y) = E.action.comp (E.lift f h) := by
  apply cancel E.Tproj_surj
  rw [← comp_assoc, ← map_comp, E.proj_lift, action_map,
    ← comp_assoc (map b E.proj), E.action_proj, comp_assoc, E.proj_lift]

end Silmaril.SSA.HeapLocal.Algebra.Equations.Proofs
