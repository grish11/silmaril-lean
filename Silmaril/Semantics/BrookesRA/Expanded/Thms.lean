module

public import Silmaril.Semantics.BrookesRA.Expanded.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Expanded.Basic
import Silmaril.Proofs.Semantics.BrookesRA.Expanded.Length

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Expanded

open Publication
attribute [local instance] byte_countable
variable {L V Γ X Y : Type} {M : Model} {n : Nat}

theorem literal_hits (m : M.hasConcrete) {μ : Memory L V} {a : View L}
    (w : WellFormed μ) (d : down a μ) (i : Fin n) (γ : Γ) :
    Hits (literal (M := M) i γ) a μ a μ (tag i) :=
  Proofs.literal_hits m w d i γ

/-- Replace a returned constant in a bind by the corresponding label.
Replay only valid rewrites in the same profile after constructing the
idle seed by mumbling the payload and injection transitions. -/
theorem replace_literal (m : M.hasConcrete) (i : Fin n) (γ : Γ) (x : X)
    {f : X → Behavior L V M Y} {g : Label n → Behavior L V M Y}
    (h : included (f x) (g (tag i))) :
    included (bind (ret x) f) (bind (literal i γ) g) :=
  Proofs.replace_literal m i γ x h

/-- One-way inclusion of all open traces, with no neutrality assumption. -/
theorem publication_included (m : M.hasConcrete) (v : UInt8) :
    included (Publication.race M v ()) (Expanded.race M v ()) :=
  Proofs.publication_included m v

theorem published (m : M.hasConcrete) (v : UInt8) :
    Hits (Expanded.race M v ()) zero start one (finish v) ((), v) :=
  Proofs.published m v

theorem stale (m : M.hasConcrete) (v : UInt8) :
    Hits (Expanded.race M v ()) zero start one (finish v) ((), 0) :=
  Proofs.stale m v

/-- Both weak profiles retain the payload and injection transitions. -/
theorem literal_length (m : M = .null ∨ M = .generating) (i : Fin n) (γ : Γ) :
    hasLength (literal (L := L) (V := V) (M := M) i γ) 2 :=
  Proofs.literal_length m i γ

theorem literal_ne_return (m : M = .null ∨ M = .generating) {a : View L} {μ : Memory L V}
    (init : Initial a μ) (i : Fin n) (γ : Γ) :
    literal (L := L) (V := V) (M := M) i γ ≠ ret (tag i) :=
  Proofs.literal_ne_return m init i γ

/-- Word lengths for the primitive fork, returned constants and Fig. 4 literals. -/
theorem race_lengths (m : M = .null ∨ M = .generating) (v : UInt8) :
    hasLength (parallel (store (M := M) () v) (load (V := UInt8) ())) 2 ∧
    hasLength (Publication.race M v ()) 6 ∧ hasLength (Expanded.race M v ()) 9 :=
  Proofs.race_lengths m v

end Silmaril.Semantics.BrookesRA.Expanded
