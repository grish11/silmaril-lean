module

public import Silmaril.SSA.RALockTranslation.Transit.Thms
public import Silmaril.SSA.RALockTranslation.Compare.Thms

/-! Release and reacquisition using reserved views in Neel
Krishnaswami's named lock machine. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {τ ρ x : A} {U T V : View A} {F : Finset L} {B C : Finset A}
  {w : WStore A (Val A)} {y z : WStore A (Val A) × Free L}
  {H : Hist A (Val A)} {v : Val A}

/-- Two independent named executions sharing the actual intermediate
state. The first returns a held resource, the second borrows it. -/
def Delivery (g : Registry A L El) (i : L) (τ ρ : A) (w : WStore A (Val A))
    (F : Finset L) (C B : Finset A) (z : WStore A (Val A) × Free L) : Prop :=
  ∃ y, (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ) (w, Free.some F) C (g.index i) y ∧
    (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) ρ) y B () z

end SSA.RALockTranslation
