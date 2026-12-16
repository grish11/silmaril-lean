module

public import Silmaril.SSA.AssertionIdeas.Rewrites.Defs

/-! # Sound rewrites and a correction to Neel Krishnaswami's §5.6 -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB
universe u
variable {H X Y Z W : Type u} {c d : Beh H X} {P : Set H} {Q : Post H X}

theorem Equation.symm (e : Equation P c d Q) : Equation P d c Q := by
  exact ⟨e.right, e.left, e.agrees.symm⟩

theorem Equation.of_left (hc : P ⊆ raw c Q) (e : Set.EqOn c d P) : Equation P c d Q := by
  exact equation_iff_guard.mpr ⟨hc, guard_iff.mpr e⟩

theorem Equation.mono {P' : Set H} {Q' : Post H X} (e : Equation P c d Q)
    (sub : P' ⊆ P) (post : Q ≤ Q') : Equation P' c d Q' := by
  apply Equation.of_left _ (fun _ m => e.agrees (sub m))
  exact fun _ m => Catastrophic.wp_mono (fun z hz => post z.1 hz) (e.left (sub m))

theorem Equation.iUnion {ι : Type*} (U : ι → Set H) :
    Equation (⋃ i, U i) c d Q ↔ ∀ i, Equation (U i) c d Q := by
  simp only [equation_iff_guard, Set.iUnion_subset_iff, guard_union, forall_and]

/-- A sharp discard criterion (§5.2) when j is constant. Taking j
to be the identity characterizes substitution of a known value. -/
theorem returnsAs_iff (j : X → Z) (h : H) (z : Z) :
    ReturnsAs c j h z ↔ seq c (fun x => ret (j x)) h = ret z h := by
  have test (R : Z × H → Prop) :
      Catastrophic.wp R (seq c (fun x => ret (j x)) h) ↔
        Catastrophic.wp (fun p => R (j p.1, p.2)) (c h) := by
    simp only [seq, Catastrophic.wp_bind, ret, Catastrophic.wp_pure]
  constructor
  · rintro ⟨ok, x, out⟩
    apply wp_ext
    intro R
    rw [test, ret, Catastrophic.wp_pure]
    have hv := ((Catastrophic.wp_iff _).mp ok).2 (x, h) out
    constructor
    · intro hR
      simpa only [hv.1] using ((Catastrophic.wp_iff _).mp hR).2 (x, h) out
    · intro hz
      refine Catastrophic.wp_mono ?_ ok
      rintro ⟨v, s⟩ ⟨e, rfl⟩
      simpa only [e] using hz
  · intro eq
    have ok : h ∈ raw c (fun x => {s | j x = z ∧ s = h}) :=
      (test (fun p => p.1 = z ∧ p.2 = h)).mp (by rw [eq]; exact (Catastrophic.wp_pure _).mpr ⟨rfl, rfl⟩)
    refine ⟨ok, ?_⟩
    by_contra none
    have no : Catastrophic.wp (fun _ => False) (seq c (fun x => ret (j x)) h) := by
      apply (test _).mpr
      obtain ⟨safe, all⟩ := (Catastrophic.wp_iff _).mp ok
      refine (Catastrophic.wp_iff _).mpr ⟨safe, ?_⟩
      rintro ⟨x, a⟩ m
      have same : a = h := (all (x, a) m).2
      exact none ⟨x, same ▸ m⟩
    rw [eq] at no
    exact (Catastrophic.wp_pure _).mp no

theorem replace_then {j : X → Z} {h : H} {z : Z} (ok : ReturnsAs c j h z)
    (k : Z → Beh H Y) : seq c (fun x => k (j x)) h = k z h := by
  have eq := (returnsAs_iff j h z).mp ok
  have e := congrArg (fun v : Catastrophic (Z × H) => v.bind fun a => k a.1 a.2) eq
  change seq (seq c (fun x => ret (j x))) k h = seq (ret z) k h at e
  simpa only [seq_assoc, ret_seq] using e

/-- Corrected spec-stable (§5.6). Only the second call needs the
stronger post and a possible return, on heaps reached by the first. -/
theorem spec_stable {R : Post H Y} (first : P ⊆ raw c Q)
    (stable : ∀ x h, h ∈ Q x → ReturnsAs c id h x) (k : X → X → Beh H Y)
    (next : ∀ x, Q x ⊆ raw (k x x) R) :
    Equation P (seq c fun x => seq c (k x)) (seq c fun x => k x x) R := by
  refine (Equation.of_left first (fun _ _ => rfl)).seq fun x => ?_
  exact Equation.symm (Equation.of_left (next x) fun h m => (replace_then (stable x h m) (k x)).symm)

end Silmaril.Proofs.SSA.AssertionIdeas
