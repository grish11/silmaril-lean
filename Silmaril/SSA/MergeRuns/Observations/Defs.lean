module

public import Silmaril.SSA.MergeRuns.Thms

/-! A Silmaril example for Neel Krishnaswami's finite and infinite observations.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.MergeRuns

/-- An infinitely branching environment with prescribed frames. On the first
move it chooses a finite budget for further moves. All moves are marked. -/
def countdown {𝔸 W : Type} (f : ℕ → W) : Env 𝔸 W where
  Q := ℕ × Option ℕ
  frame q := f q.1
  move q N acc r := N = ∅ ∧ acc = true ∧ r.1 = q.1 + 1 ∧
    ∃ n, r.2 = some n ∧ (q.2 = none ∨ q.2 = some (n + 1))

end SSA.MergeRuns
