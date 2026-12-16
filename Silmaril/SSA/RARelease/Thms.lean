module

public import Silmaril.SSA.RARelease.Defs
import Silmaril.Proofs.SSA.RARelease.Restriction

/-! Exact RA refinement for branching reads followed by finite releases. -/

@[expose] public section

namespace SSA.RARelease

open Nom RADKL

variable {n : ℕ} {V X : Type} {μ : Mem n V} {a b : View n} {c : Tick n}
  {p q : Program n V X} {z : Plan n V X}

theorem spaced_ranks (μ : Mem n V) : Ranks (spaced μ) μ := Proofs.spaced_ranks μ

variable [Nominal ℕ V] {h k l : RA.WStore ℕ V} {es fs : List (Event n V)}

/-- The final history minus the starting history gives the publications. -/
theorem Batch.delta {e : Event n V} (run : Batch h es k) : e ∈ es ↔ Has k e ∧ ¬ Has h e :=
  Proofs.delta run

/-- Full published views recover the order even across locations. -/
theorem Batch.sorted (run : Batch h es l) : es.Pairwise (fun e d => e.view.ts < d.view.ts) :=
  Proofs.sorted run

/-- No agreement of the initial reader views is required. -/
theorem Batch.unique (a : Batch h es l) (b : Batch k fs l) (eq : Unchanged n h k) : es = fs :=
  Proofs.unique a b eq

variable [Nominal ℕ X] [Finite V]

theorem safe (p : Program n V X) (rep : Represents c μ a h) :
    ¬ (raW ℕ V).Faults (compile p) h ∧ ¬ (raW ℕ V).Diverges (compile p) h := Proofs.safe p rep

variable [Finite X]

/-- All nominal outcomes have representatives with no private names. -/
theorem exitsTo_iff (rep : Represents c μ a h) {o} :
    (raW ℕ V).ExitsTo (compile p) h o ↔ ∃ r l, o = Res.mk ∅ (r, l) ∧ Output p c μ a h r l := by
  refine ⟨Proofs.decode rep, ?_⟩
  rintro ⟨r, l, rfl, out⟩
  exact ⟨∅, r, l, Proofs.realize rep out, rfl⟩

theorem refAt_iff (rep : Represents c μ a h) :
    (raW ℕ V).RefAt (compile p) (compile q) h ↔
      ∀ r l, Output p c μ a h r l → Output q c μ a h r l := Proofs.refAt_iff rep

/-- One suitably spaced packing probes all prefix evaluations at this snapshot. -/
theorem test (rep : Represents (spaced μ) μ a h)
    (ref : (raW ℕ V).RefAt (compile p) (compile q) h) (ev : Eval μ p a b z) :
    ∃ d, Eval μ q a d z ∧ Fits z.writes d b := Proofs.test rep ref ev

/-- Exact characterization with Krishnaswami's original frame quantifiers. -/
theorem refines_iff : (raW ℕ V).Refines (compile p) (compile q) (compatible n V) ↔
    ∀ μ a b z, ValidMem μ → Down μ a → Eval μ p a b z → ∃ d, Eval μ q a d z ∧ Fits z.writes d b :=
  Proofs.refines_iff

/-- Globally, any one packing per snapshot and starting view suffices.
This tests every well-formed subhistory as a snapshot in its own right. -/
theorem one_packing_iff : (raW ℕ V).Refines (compile p) (compile q) (compatible n V) ↔
    ∀ μ a, ValidMem μ → Down μ a → ∃ c h, Represents (n := n) c μ a h ∧
      (raW ℕ V).RefAt (compile p) (compile q) h := Proofs.one_packing_iff

/-- Prefix inclusion retains the entire chosen release list and the final result. -/
theorem prefix_included (ref : (raW ℕ V).Refines (compile p) (compile q) (compatible n V)) :
    Included p q := Proofs.prefix_included ref

end SSA.RARelease
