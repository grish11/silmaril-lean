module

public import Silmaril.SSA.MergeRuns.Observations.Defs

/-! The same frame stream can have all finite prefixes and no infinite run.
New Silmaril example for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {D : Finset 𝔸} {c : Tree S.R X} {h : W} {f : ℕ → W}

private theorem prefixes (f : ℕ → W) (n i : ℕ) (k : Option ℕ) (hk : k = none ∨ k = some n) :
    ∃ r qs, Trace M (countdown f) D c emp (i, k) ∅ ∅ c emp r [emp] ((i, k) :: qs)
      (List.replicate n (∅, true)) ∧
      ((i, k) :: qs).map (countdown (𝔸 := 𝔸) f).frame = (List.range' i (n + 1)).map f := by
  have fit (q : (countdown (𝔸 := 𝔸) f).Q) : (countdown (𝔸 := 𝔸) f).Fits emp q :=
    ⟨_, join_comm (join_emp _)⟩
  induction n generalizing i k with
  | zero => exact ⟨_, [], .refl D c (fit _), rfl⟩
  | succ n ih =>
    obtain ⟨r, qs, t, eq⟩ := ih (i + 1) (some n) (.inr rfl)
    have m : (countdown (𝔸 := 𝔸) f).move (i, k) ∅ true (i + 1, some n) :=
      ⟨rfl, rfl, rfl, n, rfl, hk⟩
    refine ⟨r, (i + 1, some n) :: qs, ?_, ?_⟩
    · rw [← Finset.union_empty D] at t
      simpa only [List.replicate_succ, Finset.union_empty] using
        Trace.move (fit _) m (join_comm (join_emp _))
          (Finset.disjoint_empty_left D) (Finset.disjoint_empty_left _) t
    · rw [List.range'_succ]
      exact congrArg (List.cons (f i)) eq

theorem countdown_finite (M : Machine 𝔸 S W) (f : ℕ → W) (D : Finset 𝔸) (c : Tree S.R X) (n : ℕ) :
    ∃ r qs, Trace M (countdown f) D c emp (0, none) ∅ ∅ c emp r [emp] qs
      (List.replicate n (∅, true)) ∧
      qs.map (countdown (𝔸 := 𝔸) f).frame = (List.range (n + 1)).map f := by
  obtain ⟨r, qs, t, eq⟩ := prefixes (M := M) (D := D) (c := c) f n 0 none (.inl rfl)
  rw [List.range_eq_range']
  exact ⟨r, _, t, eq⟩

private theorem remaining {q r : (countdown (𝔸 := 𝔸) f).Q} {n : ℕ} {B N : Finset 𝔸}
    {e : Tree S.R X} {k : W} (t : M.ARuns (countdown f) D c h q B N e k r) (hn : q.2 = some n) :
    ∃ m ≤ n, r.2 = some m := by
  induction t generalizing n with
  | refl => exact ⟨n, le_rfl, hn⟩
  | step _ _ _ _ _ ih => exact ih hn
  | move mv _ _ _ _ ih =>
    obtain ⟨_, _, _, _, hp, hq | hq⟩ := mv
    · rw [hn] at hq
      cases hq
    obtain rfl := Option.some.inj (hn.symm.trans hq)
    obtain ⟨m, hm, hr⟩ := ih hp
    exact ⟨m, Nat.le_succ_of_le hm, hr⟩

private theorem bounded {q : (countdown (𝔸 := 𝔸) f).Q} {n : ℕ} (hn : q.2 = some n) :
    ¬ M.AInfs (countdown f) D c h q := by
  induction n using Nat.strongRecOn generalizing D c h q with
  | ind n ih =>
    intro hi
    obtain ⟨_, _, _, _, _, _, _, _, t, mv, _, _, _, rest⟩ := hi.unfold
    obtain ⟨m, hm, eq⟩ := remaining t hn
    obtain ⟨_, _, _, k, hk, hq | hq⟩ := mv
    · rw [eq] at hq
      cases hq
    obtain rfl := Option.some.inj (eq.symm.trans hq)
    exact ih k hm hk rest

theorem countdown_not_infs (M : Machine 𝔸 S W) (f : ℕ → W) (D : Finset 𝔸) (c : Tree S.R X)
    (h : W) (q : (countdown (𝔸 := 𝔸) f).Q) : ¬ M.AInfs (countdown f) D c h q := by
  intro hi
  obtain ⟨_, _, _, _, _, _, _, _, _, mv, _, _, _, rest⟩ := hi.unfold
  obtain ⟨_, _, _, _, hk, _⟩ := mv
  exact bounded hk rest

end SSA.MergeRuns.Proofs
