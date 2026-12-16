module

public import Silmaril.SSA.RALockTranslation.Visible.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Visible

/-! Per-location currency in Neel Krishnaswami's well-formed RA machine,
parallel §§9.4(a,d,e). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine SeparationComparison.History

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {w z : WStore A V} {l ρ x n : A} {U T : View A} {H : Hist A V} {v b : V} {B : Finset A}

omit [Infinite A] in
/-- A cell owned by an SC part is visible in the whole, including in any frame. -/
theorem visible_in_frame {p f : WStore A V} {σ : A → Option V} (hp : p ∈ scA l σ)
    (hx : σ x = some v) (hj : Join p f w) : ∃ H, Visible w l x H v :=
  Proofs.visible_in_frame hp hx hj

omit [Infinite A] in
/-- Arbitrary intervening activity is harmless if these two cells survive unchanged. -/
theorem visible_of_eq (hv : Visible w l x H v)
    (hl : z.val.val l = w.val.val l) (hx : z.val.val x = w.val.val x) : Visible z l x H v :=
  Proofs.visible_of_eq hv hl hx

/-- An enabled well-formed RA operation has an actual supported tree step. -/
theorem operation_exists (a : (raSig A V).Act) (he : (raW A V).step a w ≠ none) :
    ∃ B b z, (raW A V).Step (Tree.op a) w B (Tree.ret b) z :=
  Proofs.operation_exists a he

/-- Release copies the view and binds a key fresh for the entire store. -/
theorem fork_copy (hu : w.val.val l = some (.view U))
    (st : (raW A V).Step (Tree.op ⟨RKind.fork, l⟩) w B (Tree.ret n) z) :
    B = {n} ∧ n ∉ supp (𝔸 := A) w.val ∧ z.val = w.val.put n (some (.view U)) :=
  Proofs.fork_copy hu st

/-- Acquire takes the pointwise maximum and consumes the reader's old view key. -/
theorem join_views (hu : w.val.val l = some (.view U)) (ht : w.val.val ρ = some (.view T))
    (st : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) z) :
    B = ∅ ∧ l ≠ ρ ∧ z.val = (w.val.put ρ none).put l (some (.view (U ⊔ T))) :=
  Proofs.join_views hu ht st

/-- No currency hypothesis on the arriving reader. Well-formedness prevents overshoot. -/
theorem join_visible (hv : Visible w l x H v) (ht : w.val.val ρ = some (.view T))
    (st : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) z) :
    Visible z l x H v :=
  Proofs.join_visible hv ht st

/-- The reader gets the last value and remains current at this history. -/
theorem latest_read (hv : Visible w l x H v)
    (st : (raW A V).Step (Tree.op ⟨RKind.read, (l, x)⟩) w B (Tree.ret b) z) :
    B = ∅ ∧ b = v ∧ Visible z l x H v :=
  Proofs.latest_read hv st

/-- A current writer appends strictly beyond the entire history.
All old payloads and published views survive. -/
theorem publish (hv : Visible w l x H v) (hu : w.val.val l = some (.view U))
    (st : (raW A V).Step (Tree.op ⟨RKind.write, (l, x, b)⟩) w B (Tree.ret ()) z) :
    B = ∅ ∧ ∃ t, U.ts x < t ∧ (∀ j, H.msg j ≠ none → j < t) ∧
      z.val = (w.val.put x (some (.hist (H.add t (b, U.set x t))))).put l (some (.view (U.set x t))) ∧
      Visible z l x (H.add t (b, U.set x t)) b :=
  Proofs.publish hv hu st

end SSA.RALockTranslation
