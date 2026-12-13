module

public import Silmaril.Machine.PomsetRun.Defs
public import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.OrderIsoNat

public section

namespace Silmaril.Machine.PomsetRun

open Semantics

universe u v w x y z

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x}
variable {M : Model S A L O} {P : Pomset.{y} L}

namespace Proofs

-- Number occurrences injectively. On each inclusive past, maximum number plus
-- cardinality strictly grows along edges and dominates the occurrence number.
-- Pair the two to break ties without reversing any edge.
private theorem ranked [Countable P.E] (past : P.PastFinite) :
    ∃ f : P.E → ℕ, Function.Injective f ∧ ∀ a b, P.lt a b → f a < f b := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat P.E
  let D (b : P.E) := insert b (Set.Finite.toFinset (past b))
  have mem (a b : P.E) : a ∈ D b ↔ a = b ∨ P.lt a b := by
    simp [D, Pomset.below]
  let weight (a : P.E) := (D a).sup code + (D a).card
  have bound (a : P.E) : code a ≤ weight a :=
    le_trans (Finset.le_sup ((mem a a).mpr (.inl rfl))) (Nat.le_add_right _ _)
  refine ⟨fun a => Nat.pair (weight a) (code a), fun _ _ h => inj (Nat.pair_eq_pair.mp h).2, ?_⟩
  intro a b hab
  have sub : D a ⊆ D b := by
    intro c hc
    apply (mem c b).mpr
    rcases (mem c a).mp hc with rfl | h
    · exact .inr hab
    · exact .inr (P.lt_trans h hab)
  have ne : D a ≠ D b := by
    intro eq
    have hb : b ∈ D a := eq.symm ▸ (mem b b).mpr (.inl rfl)
    rcases (mem b a).mp hb with rfl | h
    · exact P.lt_irrefl _ hab
    · exact P.lt_irrefl _ (P.lt_trans hab h)
  have lt : weight a < weight b := Nat.add_lt_add_of_le_of_lt (Finset.sup_mono sub)
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩))
  have lo := Nat.pair_lt_max_add_one_sq (weight a) (code a)
  have hi := Nat.max_sq_add_min_le_pair (weight b) (code b)
  rw [max_eq_left (bound a)] at lo
  rw [max_eq_left (bound b)] at hi
  exact lt_of_lt_of_le lo ((Nat.pow_le_pow_left lt 2).trans ((Nat.le_add_right _ _).trans hi))

/-- Pure order criterion. No transition availability or fairness follows. -/
theorem omega_schedule_iff :
    (∃ e : ℕ ≃ P.E, ∀ i j, P.lt (e i) (e j) → i < j) ↔
      Infinite P.E ∧ Countable P.E ∧ P.PastFinite := by
  constructor
  · rintro ⟨e, ho⟩
    refine ⟨Infinite.of_injective e e.injective, e.symm.injective.countable, fun b => ?_⟩
    have earlier (a : P.below b) : e.symm a.val < e.symm b := by
      apply ho
      simpa [Pomset.below] using a.property
    exact Finite.of_injective (fun a : P.below b => (⟨e.symm a, earlier a⟩ : Fin (e.symm b)))
      (fun _ _ h => Subtype.ext (e.symm.injective (congrArg Fin.val h)))
  · rintro ⟨hi, hc, hp⟩
    have : Infinite P.E := hi
    have : Countable P.E := hc
    obtain ⟨f, inj, inc⟩ := ranked hp
    let g := Equiv.ofInjective f inj
    have : Infinite (Set.range f) := Infinite.of_injective g g.injective
    let sorted := Nat.Subtype.orderIsoOfNat (Set.range f)
    refine ⟨sorted.toEquiv.trans g.symm, fun i j h => sorted.lt_iff_lt.mp ?_⟩
    have lt : g (g.symm (sorted i)) < g (g.symm (sorted j)) := inc _ _ h
    simpa using lt

variable {e : ℕ ≃ P.E} {action : ℕ → A} {state : ℕ → S}

/-- Keep the state path and all output chunks, including empty ones.
The converse uses a stream-shaped pomset; it does not recover a given order. -/
theorem observed_path_iff_exists {out : ℕ → List O} :
    (∀ i, observedStep M (state i) (out i) (state (i + 1))) ↔
      ∃ (Q : Pomset.{0} L) (f : ℕ ≃ Q.E) (as : ℕ → A),
        OmegaRun M Q f as state ∧ ∀ i, M.emit (as i) = out i := by
  constructor
  · intro h
    let as := fun i => Classical.choose (h i)
    have spec := fun i => Classical.choose_spec (h i)
    exact ⟨.ofStream (M.label ∘ as), Equiv.ulift.symm, as,
      ⟨fun _ _ hij => hij, fun _ => rfl, fun i => (spec i).1⟩, fun i => (spec i).2⟩
  · rintro ⟨Q, f, as, h, ho⟩ i
    exact ⟨as i, h.steps i, ho i⟩

/-- Weaken the order without changing any transition or its output. -/
theorem OmegaRun.of_refinement {Q : Pomset.{z} L} (r : Q.Refinement P)
    (h : OmegaRun M P e action state) :
    OmegaRun M Q (e.trans r.toEquiv.symm) action state := by
  refine ⟨fun i j hij => h.ordered i j ?_, fun i => ?_, h.steps⟩
  · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using r.lt_imp hij
  · rw [← r.label_eq, Equiv.trans_apply, Equiv.apply_symm_apply, h.labels]

theorem OmegaRun.diverges (h : OmegaRun M P e action state) :
    Trace.Diverges (observedStep M) (state 0) := by
  exact ⟨state, rfl, fun i => ⟨_, action i, h.steps i, rfl⟩⟩

/-- Execute precisely the first n occurrences, with the same endpoints and
output as the given infinite run. -/
theorem OmegaRun.initial (h : OmegaRun M P e action state) (n : ℕ) :
    ∃ D : P.FinitePrefix, D.events = {a | e.symm a < n} ∧
      Runs M D.toPomset (state 0) (List.ofFn (fun i : Fin n => action i.val)) (state n) := by
  let events := {a | e.symm a < n}
  let f : Fin n ≃ events :=
    { toFun := fun i => ⟨e i, by simp [events]⟩
      invFun := fun a => ⟨e.symm a, a.property⟩
      left_inv := fun _ => Fin.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  have down : ∀ {a b}, P.lt a b → b ∈ events → a ∈ events := by
    intro a b hab hb
    exact lt_trans (h.ordered (e.symm a) (e.symm b) (by simpa using hab)) hb
  let D : P.FinitePrefix := ⟨events, Finite.of_injective f.symm f.symm.injective, down⟩
  refine ⟨D, rfl, ?_, ?_⟩
  · rw [List.map_ofFn]
    refine ⟨(finCongr List.length_ofFn).trans f, fun i => ?_, fun i j hij => ?_⟩
    · rw [List.get_ofFn]
      exact h.labels i.val
    · exact h.ordered i.val j.val hij
  · clear D down f events
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      exact Cslib.LTS.MTr.stepR _ ih (h.steps n)

theorem OmegaRun.prefixAccepts (h : OmegaRun M P e action state) (n : ℕ) :
    PrefixAccepts M P (state 0)
      ((List.ofFn (fun i : Fin n => action i.val)).flatMap M.emit) (state n) := by
  obtain ⟨D, _, run⟩ := OmegaRun.initial h n
  exact ⟨D, _, run, rfl⟩

/-- Both prefix representations concatenate the same batches in step order. -/
theorem OmegaRun.toInfRuns_prefixEvents (h : OmegaRun M P e action state) (n : ℕ) :
    h.toInfRuns.prefixEvents n =
      (List.ofFn (fun i : Fin n => action i.val)).flatMap M.emit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [InfTrace.InfRuns.prefixEvents_succ, ih, List.ofFn_succ_last, List.flatMap_append]
    simp [OmegaRun.toInfRuns]

end Proofs

end Silmaril.Machine.PomsetRun
