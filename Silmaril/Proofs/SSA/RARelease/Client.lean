module

public import Silmaril.SSA.RARelease.Boundary.Thms

/-! Positive tests of a read transformation and a concrete local publication. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RADKL Traces
open RADKL.Boundary (old recent initial pair valid_initial valid_pair)

theorem one_key {V X : Type} [Nominal ℕ V] [Nominal ℕ X] [Finite V] [Finite X]
    (v : V) (ws : List (Fin 1 × V)) (x : X) :
    let p : Program 1 V X := .ret ⟨(0, v) :: ws, x⟩
    (raW ℕ V).Refines (compile (.ask 0 fun _ => p)) (compile p) (compatible 1 V) := by
  intro p
  apply RARelease.refines_iff.mpr
  intro μ a b z _ _ ev
  cases ev with
  | ask m _ _ _ tail =>
    cases tail
    exact ⟨a, .ret, le_max_left .., fun j ne => (ne (Subsingleton.elim j 0)).elim⟩

private theorem outgoing : (Trace.mk old.view [(initial, pair 0)] (recent 0).view).Valid := by
  classical
  have hm := valid_pair 0 le_rfl (by decide)
  have sub : initial ⊆ pair 0 := by simp [initial, pair]
  have a := valid_initial.causal old (by simp [initial])
  have b := hm.causal (recent 0) (by simp [pair])
  have le : old.view ≤ (recent 0).view := fun _ => by change (0 : ℚ) ≤ 2; decide
  refine ⟨by simp [valid_initial, hm, sub], by simp, by simpa, ⟨(initial, pair 0), by simp, b⟩, le, ?_⟩
  rintro s hit m mem new
  have eq := List.mem_singleton.mp hit
  subst s
  have : m = recent 0 := Finset.mem_singleton.mp
    ((Finset.mem_insert.mp mem).resolve_left (fun h => new (by simp [initial, h])))
  subst m
  exact ⟨le, le_rfl, by decide⟩

theorem local_store :
    store 0 true ⟨old.view, [(initial, pair 0)], (recent 0).view⟩ () := by
  classical
  refine Traces.Close.seed outgoing ⟨initial, recent 0, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp [initial, pair, Finset.pair_comm]
  · simp [initial, old, recent]
  · funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i; simp [Msg.time, recent]

end SSA.RARelease.Proofs
