module

public import Silmaril.SSA.AssertionPowerset.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.Proofs.SSA.AssertionPowerset.Iteration.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB

universe u
variable {D H X Y : Type u}

/-- The loop in the indexed Elgot model is exactly §6.1 iteration at the fixed environment. -/
theorem iter_eq_dagger (g : D × X → Beh H (Y ⊕ X)) (d : D) (x : X) :
    (contMonad H).iter g (d, x) = dagger (fun z => g (d, z)) x :=
  Proofs.iter_eq_dagger g d x

theorem approx_mono (c : X → Beh H (Y ⊕ X)) : Monotone (approx c) :=
  Proofs.approx_mono c

theorem dagger_fix (c : X → Beh H (Y ⊕ X)) (x : X) :
    dagger c x = seq (c x) (Sum.elim ret (dagger c)) :=
  Proofs.dagger_fix c x

theorem dagger_le (c : X → Beh H (Y ⊕ X)) (k : X → Beh H Y)
    (h : ∀ x, seq (c x) (Sum.elim ret k) ≤ k x) : dagger c ≤ k :=
  Proofs.dagger_le c k h

/-- Every fault of a least loop already appears after finitely many unfoldings. -/
theorem dagger_fault (c : X → Beh H (Y ⊕ X)) (x : X) (h : H) :
    dagger c x h = ⊤ ↔ ∃ n, approx c n x h = ⊤ :=
  Proofs.dagger_fault c x h

/-- (M2) All equations of the original, intrinsically typed λ_lab hold.
The interpretation supplies the types and primitives, never the iteration laws. -/
theorem sound_lab {S : SSA.Sig} (I : SSA.Interp S (model H))
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {a b : SSA.LTm S Γ L P}
    (eq : SSA.LEqv a b) : I.interpL a = I.interpL b :=
  I.sound_lab eq

end Silmaril.SSA.AssertionPowerset
