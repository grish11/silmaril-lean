module

public import Silmaril.SSA.CoherentUnion.Example.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs
public import Silmaril.SSA.Krishnaswami.Thread.Held.Defs
import Silmaril.Proofs.SSA.CoherentUnion.Example

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.CoherentUnion.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {D : Finset ℕ} {ℓ : ℕ} {Post : PostL T K}

/-- The subject is also the denotation of the standard N1 region.
This uses only its term, independently of N1's assertions. -/
theorem subject_den (ℓ a : ℕ) : (n1L (𝔸 := ℕ)).den (((), a), ℓ) = cycle ℓ :=
  Proofs.subject_den ℓ a

/-- Both physical entries are compatible with every allowed lockset
and admit a fitting start above any finite reservation. -/
theorem entries (ℓ : ℕ) (D : Finset ℕ) (q : LPart ℕ (Heap ℕ) T.Fml)
    (mem : q ∈ post ℓ ()) :
    (∀ m O, q.2.Allows m O → HeldInv T.lvl q.1 O) ∧
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 :=
  Proofs.entries ℓ D q mem

/-- At ceiling zero a bare return bounds the cycle at the whole lock. -/
theorem whole_bound (key : ℓ ∈ D) (mem : whole ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (Tree.ret ()) (whole ℓ) :=
  Proofs.whole_bound key mem

/-- At ceiling one the cycle is its own total upper bound on the half. -/
theorem share_bound (key : ℓ ∈ D) (mem : share ℓ ∈ Post ()) :
    Bounds Post D (cycle ℓ) (cycle ℓ) (share ℓ) :=
  Proofs.share_bound key mem

/-- No tree works on both, even at a single reservation and for an arbitrary post. -/
theorem no_common (ℓ : ℕ) (D : Finset ℕ) (Post : PostL T K) (b : T.Tr ((model ℕ).lab K)) :
    ¬ (Bounds Post D (cycle ℓ) b (whole ℓ) ∧ Bounds Post D (cycle ℓ) b (share ℓ)) :=
  Proofs.no_common ℓ D Post b

/-- Krishnaswami's A∪ fails in the standard heap. Each singleton has
a uniform witness, and their union has only pointwise witnesses. -/
theorem counterexample (ℓ : ℕ) (s : Finset ℕ) :
    Uniform (post ℓ) s (cycle ℓ) {whole ℓ} ∧
    Uniform (post ℓ) s (cycle ℓ) {share ℓ} ∧
    Pointwise (post ℓ) s (cycle ℓ) ({whole ℓ} ∪ {share ℓ}) ∧
    ¬ Uniform (post ℓ) s (cycle ℓ) ({whole ℓ} ∪ {share ℓ}) :=
  Proofs.counterexample ℓ s

end
end SSA.Pool.CoherentUnion.Example
