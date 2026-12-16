module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Backed

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6.
See `NOTICES/KrishnaswamiSSA` for attribution and revision. -/

public section
namespace SSA.SeparationComparison.Reachable.Proofs
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

variable {τ x : A} {h g w : WStore A (Val A)} {H : Hist A (Val A)} {U P : View A} {v : Val A}

omit [Infinite A] in
private theorem at_last (cur : Current h.val τ) (key : h.val.val τ = some (.view U))
    (hist : h.val.val x = some (.hist H)) : H.Last (U.ts x) := by
  obtain ⟨T, a, last⟩ := cur
  cases key.symm.trans a
  exact last _ _ hist

-- Local coordinates are dominated by currency, absent ones by initialization.
-- Only the peer's histories can contribute genuinely new information.
theorem peer_iff (j : Join h g w) (init : Backed w.val) (cur : Current h.val τ)
    (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (msg : H.msg (U.ts x) = some (v, P)) :
    ExactRead x v U H ↔ ∀ y K, g.val.val y = some (.hist K) → P.ts y ≤ U.ts y := by
  rw [← read_iff key hist v, read_current_iff key hist (at_last cur key hist) msg]
  refine ⟨fun le y _ _ => le y, fun peer y => ?_⟩
  by_cases z : P.ts y = 0
  · simp [z]
  obtain ⟨K, atY⟩ := init _ _ P (Store.join_val j hist) ⟨_, _, msg⟩ y z
  have split : Join h.val g.val w.val := j
  rw [(Store.join_iff.mp split).2, Store.union_val] at atY
  rcases (Store.join_iff.mp split).1 y with e | e
  · rw [e] at atY
    exact peer y K atY
  have localY : h.val.val y = some (.hist K) := by simpa [e] using atY
  exact (at_last cur key localY).2 _ (h.wf _ _ P hist ⟨_, _, msg⟩ _ _ localY)

theorem reachable_read {D : Finset A} {p : Heap A} {c d : Tree (raSig A (Val A)).R X}
    (run : (raW A (Val A)).Reaches c (start D p) d w) (j : Join h g w) (cur : Current w.val τ)
    (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (msg : H.msg (U.ts x) = some (v, P)) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ∧
      (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h := by
  have init := backed_reaches (backed_initial D p) run
  have whole := peer_iff (join_emp w) init cur (Store.join_val j key) (Store.join_val j hist) msg
  have good := whole.mpr (fun _ _ e => by cases e)
  exact ⟨(read_iff key hist v).mpr good, (read_along_iff key hist v).mpr good⟩

end SSA.SeparationComparison.Reachable.Proofs
