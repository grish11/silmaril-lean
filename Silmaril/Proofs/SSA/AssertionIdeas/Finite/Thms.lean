module

public import Silmaril.SSA.AssertionIdeas.Finite.Defs
import Mathlib.Data.Set.Card

/-! # Deciding the original equation for finite flowcharts -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Finite

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Finite
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

variable {H X Y : Type}

private theorem plateau {A : Type} [Fintype A] (s : Nat → Set A) (dec : Antitone s) :
    ∃ n ≤ Fintype.card A, s (n + 1) = s n := by
  by_contra! strict
  have bound (n : Nat) (hn : n ≤ Fintype.card A + 1) : (s n).ncard + n ≤ Fintype.card A := by
    induction n with
    | zero => simpa using (Set.ncard_le_ncard (Set.subset_univ (s 0)))
    | succ n ih =>
      have prev := ih (by omega)
      have sub := dec (Nat.le_succ n)
      have diff := strict n (by omega)
      have smaller : (s (n + 1)).ncard < (s n).ncard := Set.ncard_lt_ncard (lt_of_le_of_ne sub diff)
      omega
  have := bound (Fintype.card A + 1) le_rfl
  omega

/-- A uniform bound, independent of the postcondition, number of
exits, nondeterminism and initial state. -/
theorem bounded [Fintype H] [Fintype X] (c : X → Beh H (Y ⊕ X)) (x : X) :
    dagger c x = approx c (Fintype.card (X × H)) x := by
  funext h
  apply wp_ext
  intro R
  let S : Nat → Set (X × H) := fun n =>
    {p | Catastrophic.wp R (approx c n p.1 p.2)}
  have dec : Antitone S := by
    intro i j le p m
    exact (wp_le _ _).mpr ((approx_mono c le p.1 p.2).trans ((wp_le _ _).mp m))
  obtain ⟨n, hn, fixed⟩ := plateau S dec
  let Q := fun y => {t | R (y, t)}
  let I := fun a => {t | (a, t) ∈ S n}
  have inv : InductiveAt c I Q := by
    intro a t ht
    have m : (a, t) ∈ S (n + 1) := fixed.symm ▸ ht
    change t ∈ raw (seq (c a) (Sum.elim ret (approx c n))) Q at m
    rw [raw_seq] at m
    refine Catastrophic.wp_mono ?_ m
    rintro ⟨y | b, u⟩ out
    · change u ∈ raw (ret y) Q at out
      rwa [raw_ret] at out
    · exact out
  exact ⟨fun all => (wp_iSup _ _).mp all _, fun m => inv.sound x (dec hn (show (x, h) ∈ S _ from m))⟩

end Silmaril.Proofs.SSA.AssertionIdeas.Finite
