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

theorem computes_row (r : Row H X) : Computes (row r) (denote r) := by
  intro R h
  cases e : r h <;> simp [row, denote, e, List.all_eq_true]

theorem computes_pure (x : X) : Computes (pure (H := H) x) (ret x) := by
  exact fun R h => (Catastrophic.wp_pure (Q := fun z => R z = true) (x, h)).symm

variable {f g : Query H X} {c d : Beh H X}

theorem Computes.bind {k : X → Query H Y} {e : X → Beh H Y} (ok : Computes f c)
    (next : ∀ x, Computes (k x) (e x)) : Computes (bind f k) (seq c e) := by
  intro R h
  rw [Finite.bind, ok, seq, Catastrophic.wp_bind]
  exact ⟨Catastrophic.wp_mono fun z => (next z.1 R z.2).mp,
    Catastrophic.wp_mono fun z => (next z.1 R z.2).mpr⟩

theorem Computes.gate (ok : Computes f c) (p : H → Bool) :
    Computes (gate p f) (Ghost.guard {h | p h = true} c) := by
  intro R h
  cases m : p h <;> simp [Finite.gate, Ghost.guard, m, ok R h]

theorem computes_loop [Fintype H] [Fintype X] {q : X → Query H (Y ⊕ X)} {b : X → Beh H (Y ⊕ X)}
    (ok : ∀ x, Computes (q x) (b x)) (x : X) : Computes (loop q x) (dagger b x) := by
  have go (n : Nat) (x : X) : Computes (stages q n x) (approx b n x) := by
    induction n generalizing x with
    | zero => exact fun _ _ => iff_of_true rfl Catastrophic.wp_bot
    | succ n ih =>
      apply Computes.bind (ok x)
      rintro (y | a)
      · exact computes_pure y
      · exact ih a
  rw [bounded]
  exact go _ x

/-- An executable decision procedure given implementations of the
queries. In particular, `computes_loop` and `computes_row` build
both tests from finite transition tables. -/
theorem check_iff [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (p : H → Bool) (q : X × H → Bool) (left : Computes f c) (right : Computes g d) :
    check p f g q = true ↔ Equation {h | p h = true} c d (fun x => {h | q (x, h) = true}) := by
  have test (h : H) (z : X × H) :
      f (fun o => decide (o ≠ z)) h = g (fun o => decide (o ≠ z)) h ↔
        (Catastrophic.wp (· ≠ z) (c h) ↔ Catastrophic.wp (· ≠ z) (d h)) := by
    rw [Bool.eq_iff_iff, left, right]
    simp only [decide_eq_true_eq]
  rw [check, decide_eq_true_eq, equation_iff_tests]
  simp only [test, left q, right q, Set.subset_def, Set.mem_ofPred_eq, raw, forall_and]

theorem same_iff [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (left : Computes f c) (right : Computes g d) : same f g = true ↔ c = d := by
  rw [same, check_iff _ _ left right]
  have safe (h : H) : (f (fun _ => true) h || g (fun _ => true) h) = true ↔
      c h ≠ ⊤ ∨ d h ≠ ⊤ := by
    rw [Bool.or_eq_true, left, right]
    simp only [Catastrophic.wp_true_iff]
  constructor
  · intro e
    funext h
    by_cases m : c h ≠ ⊤ ∨ d h ≠ ⊤
    · exact e.agrees ((safe h).mpr m)
    · push Not at m
      exact m.1.trans m.2.symm
  · rintro rfl
    have ht : {h | (f (fun _ => true) h || g (fun _ => true) h) = true} ⊆
        raw c (fun _ => {h | true = true}) := by
      intro h m
      simpa only [raw, Set.mem_ofPred_eq, Catastrophic.wp_true_iff, or_self] using (safe h).mp m
    exact ⟨ht, ht, fun _ _ => rfl⟩

end Silmaril.Proofs.SSA.AssertionIdeas.Finite
