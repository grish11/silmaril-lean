module

public import Silmaril.SSA.RALockTranslation.Delivery.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Delivery

/-! Release and reacquisition using reserved views in Neel
Krishnaswami's named lock machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {τ ρ x : A} {U T V : View A} {F : Finset L} {B C : Finset A}
  {w : WStore A (Val A)} {y z : WStore A (Val A) × Free L}
  {H : Hist A (Val A)} {v : Val A}

/-- The temporary binders may be chosen distinct and fresh for D.
This constructs two actual exits without a scheduling assumption. -/
theorem delivery_exists (hr : ρ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hv : w.val.val ρ = some (.view V)) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧ Delivery g i τ ρ w F {n} {m} z :=
  Proofs.delivery_exists hr hu ht hv D

/-- The lock receives T ⊔ U and the receiver receives V ⊔ (T ⊔ U).
No histories change. A sender distinct from both keys keeps its view. -/
theorem delivery_store (hr : ρ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hv : w.val.val ρ = some (.view V))
    (ex : Delivery g i τ ρ w F C B z) :
    z.2 = Free.some (F.erase i) ∧
      z.1.val = (w.val.put (g.key i) (some (.view (T ⊔ U)))).put ρ (some (.view (V ⊔ (T ⊔ U)))) :=
  Proofs.delivery_store hr hu ht hv ex

/-- A current writer publishes visibility to the reserved lock view. -/
theorem return_visible {b : El (g.sort i)} (hv : Visible w τ x H v)
    (ex : (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ) (w, Free.some F) C b y) :
    Visible y.1 (g.key i) x H v :=
  Proofs.return_visible hv ex

/-- A successful acquisition imports visibility at the receiver's
own key, even when its previous view was stale. -/
theorem borrow_visible (hv : Visible w (g.key i) x H v)
    (ex : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) ρ) (w, Free.some F) B () z) :
    Visible z.1 ρ x H v :=
  Proofs.borrow_visible hv ex

/-- Every completed handoff enables a read of precisely the
released value. No other cell needs to be current. -/
theorem delivery_read {b : Val A} {D : Finset A} (hv : Visible w τ x H v)
    (ex : Delivery g i τ ρ w F C B z) :
    (∃ p, (lockMachine g.locks).Step (memOp El ⟨.read, (ρ, x)⟩) z D (Tree.ret b) p) ↔
      D = ∅ ∧ b = v :=
  Proofs.delivery_read hv ex

/-- Carry the very same guard heap from one private key to the
other. At the intermediate state the lock owns it and satisfies
its registered invariant. The external frame is unchanged. -/
theorem delivery_owned {k h j : Heap A} {f : WStore A (Val A)}
    (hk : k ∈ guard (g.inv i)) (sep : Disjoint k.dom h.dom)
    (hw : w ∈ star (star (star (scA τ (k.union h).val) (reserve (g.key i))) (scA ρ j.val)) {f})
    (ex : Delivery g i τ ρ w F C B z) :
    Join k j (k.union j) ∧
      (∃ p, (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ)
          (w, Free.some F) C (g.index i) (p, Free.some (insert i F)) ∧
        p ∈ star (star (star (scA τ h.val) (scA (g.key i) k.val ∩ g.locks.R i)) (scA ρ j.val)) {f} ∧
        (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) ρ) (p, Free.some (insert i F)) B () z) ∧
      z.1 ∈ star (star (scA τ h.val) (star (reserve (g.key i)) (scA ρ (k.union j).val))) {f} :=
  Proofs.delivery_owned hk sep hw ex

/-- The unlocked history example with a reserved lock view. From
the same post-write state the reader can get either value directly.
Every delivery makes its next read at the same key return the new value. -/
theorem compare_delivery {l : A} (hn : τ ≠ ρ) (hx : τ ≠ x) (hr : ρ ≠ x) (m n : ℕ)
    {f : WStore A (Val A)} (frame : Join (SeparationComparison.History.initial τ ρ x m) f w)
    (key : f.val.val l = some (.view T)) :
    let g := cellRegistry l x
    let M := lockMachine g.locks
    ∃ s, M.Step (memOp One ⟨.write, (τ, x, .num n)⟩) (w, Free.some ∅) ∅
        (Tree.ret ()) (s, Free.some ∅) ∧
      (∀ b : Val A, b = .num m ∨ b = .num n →
        ∃ t, M.Step (memOp One ⟨.read, (ρ, x)⟩) (s, Free.some ∅) ∅ (Tree.ret b) t) ∧
      (∃ C B z, Delivery g () τ ρ s ∅ C B z) ∧
      (∀ C B z, Delivery g () τ ρ s ∅ C B z → ∀ D b,
        (∃ t, M.Step (memOp One ⟨.read, (ρ, x)⟩) z D (Tree.ret b) t) ↔ D = ∅ ∧ b = .num n) :=
  Proofs.compare_delivery hn hx hr m n frame key

end SSA.RALockTranslation
