module

public import Silmaril.SSA.RALockRegistry.Support.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Support

/-! Finite support of Neel Krishnaswami's view-lock families and the
discrete free-lock table in Parallel §§8 and 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation
open scoped Pointwise

variable {A V Srt L X : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L] [Nominal A X]
  {I : HInv A V} {l a : A} {s : Srt} {e : El s} {g : Registry A L El} {i : L}
  {F : Finset L} {B D : Finset A}

/-- Every realization contains the entire footprint. -/
theorem footprint_part {p : WStore A V} {b : El s} (hp : p ∈ (viewLock I l s e).sat b) :
    footprint I l ⊆ (↑(supp (𝔸 := A) p) : Set A) :=
  Proofs.footprint_part hp

/-- Empty families can erase their parameters. For a realizable family
even its least support includes the footprint. -/
theorem footprint_family (hp : ((viewLock I l s e).sat e).Nonempty) :
    footprint I l ⊆ (↑(supp (𝔸 := A) (viewLock I l s e)) : Set A) :=
  Proofs.footprint_family hp

/-- The common support premise of plan_parallel bounds every usable
key and every guarded address, even for an infinite index type. -/
theorem registration_bound (hD : ∀ j, supp (g.family j) ⊆ D) (hi : (g.locks.R i).Nonempty) :
    footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) :=
  Proofs.registration_bound hD hi

/-- A free entry requires the footprint in the shared store. -/
theorem free_part {w : WStore A (Val A)}
    (hw : (w, Free.some F) ∈ LockInv g.locks) (hi : i ∈ F) :
    footprint (g.inv i) (g.key i) ⊆ (↑(supp (𝔸 := A) w) : Set A) :=
  Proofs.free_part hw hi

/-- Supporting the whole shared invariant already forces a common bound.
The free-index component is discrete even if the indices are names. -/
theorem invariant_bound (hD : Supports (↑D : Set A) (LockInv g.locks))
    (hi : (g.locks.R i).Nonempty) : footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) :=
  Proofs.invariant_bound hD hi

end SSA.RALockRegistry
