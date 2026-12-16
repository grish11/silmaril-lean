module

public import Silmaril.SSA.AssertionIdeas.Rewrites.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Rewrites.Thms

/-! # Sound rewrites and a correction to Neel Krishnaswami's §5.6 -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB
universe u
variable {H X Y Z W : Type u} {c d : Beh H X} {P : Set H} {Q : Post H X}

theorem Equation.symm (e : Equation P c d Q) : Equation P d c Q :=
  Proofs.SSA.AssertionIdeas.Equation.symm e

theorem Equation.of_left (hc : P ⊆ raw c Q) (e : Set.EqOn c d P) : Equation P c d Q :=
  Proofs.SSA.AssertionIdeas.Equation.of_left hc e

theorem Equation.mono {P' : Set H} {Q' : Post H X} (e : Equation P c d Q)
    (sub : P' ⊆ P) (post : Q ≤ Q') : Equation P' c d Q' :=
  Proofs.SSA.AssertionIdeas.Equation.mono e sub post

theorem Equation.iUnion {ι : Type*} (U : ι → Set H) :
    Equation (⋃ i, U i) c d Q ↔ ∀ i, Equation (U i) c d Q :=
  Proofs.SSA.AssertionIdeas.Equation.iUnion U

/-- A sharp discard criterion (§5.2) when j is constant. Taking j
to be the identity characterizes substitution of a known value. -/
theorem returnsAs_iff (j : X → Z) (h : H) (z : Z) :
    ReturnsAs c j h z ↔ seq c (fun x => ret (j x)) h = ret z h :=
  Proofs.SSA.AssertionIdeas.returnsAs_iff j h z

theorem replace_then {j : X → Z} {h : H} {z : Z} (ok : ReturnsAs c j h z)
    (k : Z → Beh H Y) : seq c (fun x => k (j x)) h = k z h :=
  Proofs.SSA.AssertionIdeas.replace_then ok k

/-- Corrected spec-stable (§5.6). Only the second call needs the
stronger post and a possible return, on heaps reached by the first. -/
theorem spec_stable {R : Post H Y} (first : P ⊆ raw c Q)
    (stable : ∀ x h, h ∈ Q x → ReturnsAs c id h x) (k : X → X → Beh H Y)
    (next : ∀ x, Q x ⊆ raw (k x x) R) :
    Equation P (seq c fun x => seq c (k x)) (seq c fun x => k x x) R :=
  Proofs.SSA.AssertionIdeas.spec_stable first stable k next

/-- No partial-correctness postcondition can force a return (§5.11). -/
theorem no_return (h : H) (z : X) :
    (∀ R, h ∈ raw (⊥ : Beh H X) R) ∧ ¬ ReturnsAs (⊥ : Beh H X) id h z :=
  Proofs.SSA.AssertionIdeas.no_return h z

variable {L V : Type} [DecidableEq L]

/-- Hiding the result of allocation still leaves a visible cell. -/
theorem leak (h : Heap L V) (v : V) :
    seq (Heap.alloc v) (fun _ => ret ()) h ≠ ret () h :=
  Proofs.SSA.AssertionIdeas.leak h v

theorem flip_on {l : L} {h : Heap L Bool} {b : Bool} (hit : h.get l = some b) :
    flipCell l h = Catastrophic.pure ((), h.put l (some (!b))) :=
  Proofs.SSA.AssertionIdeas.flip_on hit

theorem flip_local (l : L) : Local (flipCell l) :=
  Proofs.SSA.AssertionIdeas.flip_local l

/-- The proposed postcondition preserves ownership and the returned
value. Both calls are deterministic and terminate. -/
theorem flip_valid (l : L) :
    Triple (Set.range (Heap.cell l)) (flipCell l) (fun y => {h | y = () ∧ h ∈ Set.range (Heap.cell l)}) :=
  Proofs.SSA.AssertionIdeas.flip_valid l

/-- The §5.6 inference fails even under a valid framed specification. -/
theorem flip_not_stable (l : L) (Q : Post (Heap L Bool) Unit) :
    ¬ Equation (Set.range (Heap.cell l)) (seq (flipCell l) (fun _ => flipCell l)) (flipCell l) Q :=
  Proofs.SSA.AssertionIdeas.flip_not_stable l Q

end Silmaril.SSA.AssertionIdeas
