module

public import Silmaril.SSA.HeapLocal.Quotient.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y : Alg A H b} {U V : Family A H}

/-- Surjectivity lifts through restriction. A lift of a value has exactly the same footprint. -/
theorem map_surj (f : Hom U V) (h : Function.Surjective f) : Function.Surjective (map b f) := by
  intro c
  rcases Out.fresh c.run ∅ with e | ⟨B, y, e, _⟩
  · let a : T b U := ⟨c.heap, Out.fail, .failure (failure_iff.mp (e ▸ c.valid))⟩
    exact ⟨a, Local.ext rfl ((map_fail f (c := a) rfl).trans e.symm)⟩
  · obtain ⟨x, rfl⟩ := h y
    have hd := success_iff.mp (e ▸ c.valid)
    rw [f.map_fp] at hd
    let a : T b U := ⟨c.heap, Out.ok B x, .success B x hd⟩
    exact ⟨a, Local.ext rfl ((map_ok f (c := a) (B := B) (x := x) rfl).trans e.symm)⟩

/-- The action respects the entire intersection of kernels. -/
theorem action_respects (E : Equations X) (u v : T b X.A)
    (e : map b E.proj u = map b E.proj v) : E.proj (act X u) = E.proj (act X v) := by
  apply Quotient.sound
  have eq := congrArg Local.heap e
  change u.heap = v.heap at eq
  refine ⟨((act X).map_fp u).trans (eq.trans ((act X).map_fp v).symm), ?_⟩
  intro Z f hf
  have k := action_map f
  have m : map b (underlying f) u = map b (underlying f) v := by
    rw [← E.proj_lift f hf, map_comp, apply_comp, apply_comp, e]
  exact (app_eq k u).symm.trans ((congrArg (act Z) m).trans (app_eq k v))

end Silmaril.SSA.HeapLocal.Algebra.Proofs
