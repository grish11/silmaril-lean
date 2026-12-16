module

public import Silmaril.SSA.TypedCompleteness.Direct.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Direct.Reduction

/-!
# Syntactic normalization for Neel Krishnaswami's typed C2

New results for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness.Direct

open Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {d n : ℕ} {t : RTm (model N) Γ (.arr A) .reg}
  {l : sig.LTy} {r s : Reg sig Γ l} {P : Assn (model N) Γ}
  {L : LTyR (model N) Γ l} {ε : Fx} {μ : Mode}

/-- Increase either syntactic bound. -/
theorem grow (ht : Block A d n t) {i j : ℕ} (hi : d ≤ i) (hj : n ≤ j) : Block A i j t :=
  Proofs.grow ht hi hj

/-- Renaming data variables preserves both bounds. -/
theorem rename (ht : Block A d n t) (ρ : Ren Γ Δ) : Block A d n (t.ren ρ) :=
  Proofs.rename ht ρ

/-- No typing assumption. The equation is in the original unrefined theory. -/
theorem flatten {r : Reg sig Γ (.arr A)} (hr : heapStraight r) :
    ∃ u d n, Block A d n (realize (model N) u) ∧ LEqv r u :=
  Proofs.flatten hr

/-- S8 on the real embedding used by C2. The target partial typing keeps
the grade, assumptions and exits of the supplied typing. -/
theorem rewrite (eq : LEqv r s)
    (d : Der (specs N) (effects N) (.reg μ L (realize (model N) r) P ε)) :
    Der (specs N) (effects N) (.reg .part L (realize (model N) s) P ε) ∧
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  Proofs.rewrite eq d

/-- Choose a direct block by flattening `encode r`, then use the *same*
block at any refined contract admitting a typing of the original. -/
theorem route {u : Reg sig Γ (.arr l.erase)} (e : LEqv (encode r) u)
    (h : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε)) :
    Der (specs N) (effects N)
      (.eqReg L (realize (model N) r) (realize (model N) (decode l u)) P) :=
  Proofs.route e h

/-- Exact reduction to direct single-exit blocks, permissive posts and bare comparisons. -/
theorem typedC2_iff_blocks : TypedC2 N ↔ BlockC2 N :=
  Proofs.typedC2_iff_blocks

end SSA.TypedCompleteness.Direct
