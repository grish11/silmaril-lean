module

public import Silmaril.Prelude.OffsetSet.Placement.Defs

public section
namespace Silmaril.Proofs.Prelude.OffsetSet.Placement

open Silmaril.OffsetSet.Placement

theorem le_alignUp (c : Nat) {a : Nat} (ha : 0 < a) : c ≤ alignUp c a := by
  have := Nat.mod_add_div' (c + a - 1) a
  have := Nat.mod_lt (c + a - 1) ha
  unfold alignUp
  omega

theorem alignUp_le {c a n : Nat} (ha : 0 < a) (hc : c ≤ n) (hn : a ∣ n) :
    alignUp c a ≤ n := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.mul_comm a k] at hc ⊢
  exact Nat.mul_le_mul_right a ((Nat.div_le_iff_le_mul ha).mpr (by omega))

theorem alignment_pow2 (fs : List Field) (h : ∀ f ∈ fs, ∃ k : Nat, f.align = 2 ^ k) :
    (∃ k : Nat, alignment fs = 2 ^ k) ∧ alignment fs = (fs.map Field.align).foldr max 1 := by
  induction fs with
  | nil => exact ⟨⟨0, rfl⟩, rfl⟩
  | cons f fs ih =>
    obtain ⟨k, hk⟩ := h f (by simp)
    obtain ⟨⟨l, hl⟩, hm⟩ := ih fun g hg => h g (by simp [hg])
    simp only [alignment, List.map_cons, List.foldr_cons, ← hm, hk, hl]
    rcases Nat.le_total (2 ^ k) (2 ^ l) with e | e
    · rw [Nat.max_eq_right e, Nat.lcm_eq_right_iff_dvd.mpr
        ((Nat.pow_dvd_pow_iff_pow_le_pow (by decide)).mpr e)]
      exact ⟨⟨l, rfl⟩, rfl⟩
    · rw [Nat.max_eq_left e, Nat.lcm_eq_left_iff_dvd.mpr
        ((Nat.pow_dvd_pow_iff_pow_le_pow (by decide)).mpr e)]
      exact ⟨⟨k, rfl⟩, rfl⟩

theorem fields?_eq_some (ps : List (Nat × Nat)) (fs : List Field) :
    fields? ps = some fs ↔ fs.map Field.toPair = ps := by
  unfold fields?
  induction ps generalizing fs with
  | nil => simp
  | cons p ps ih =>
    rw [List.mapM_cons]
    rcases p with ⟨n, a⟩
    cases fs with
    | nil => simp [Option.bind_eq_some_iff]
    | cons f fs =>
      rcases f with ⟨m, b, hb⟩
      by_cases ha : 0 < a <;> simp [Field.ofPair?, Field.toPair, ha, Option.bind_eq_some_iff, ih] <;> grind

theorem fields?_isSome (ps : List (Nat × Nat)) :
    (fields? ps).isSome ↔ ∀ p ∈ ps, 0 < p.2 := by
  unfold fields?
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases List.mapM Field.ofPair? ps <;> by_cases h : 0 < p.2 <;> simp [Field.ofPair?, h]

theorem fields (fs : List Field) (i c : Nat) : (placeFrom i c fs).map Row.field = fs := by
  induction fs generalizing i c with
  | nil => rfl
  | cons f fs ih => simp [placeFrom, Field.at, Row.field, ih]

theorem indices (fs : List Field) (i c : Nat) :
    (placeFrom i c fs).map Row.index = List.range' i fs.length := by
  induction fs generalizing i c with
  | nil => rfl
  | cons f fs ih => simp [placeFrom, Field.at, ih, List.range'_succ]

theorem placed (fs : List Field) (i c : Nat) :
    Placed i c (placeFrom i c fs) (extentFrom c fs) := by
  induction fs generalizing i c with
  | nil => rfl
  | cons f fs ih => exact ⟨rfl, rfl, ih _ _⟩

theorem reconstruct {rs : List Row} {i c hi : Nat} (h : Placed i c rs hi) :
    placeFrom i c (rs.map Row.field) = rs ∧ extentFrom c (rs.map Row.field) = hi := by
  induction rs generalizing i c with
  | nil => exact ⟨rfl, h⟩
  | cons r rs ih =>
    obtain ⟨rfl, hs, ht⟩ := h
    obtain ⟨hr, he⟩ := ih ht
    simp only [List.map_cons, placeFrom, Field.at, Row.field, extentFrom, ← hs]
    exact ⟨congrArg (r :: ·) hr, he⟩

theorem ordered {rs : List Row} {i c hi : Nat} (h : Placed i c rs hi) :
    rs.Pairwise (fun r t => r.span.stop ≤ t.span.start) ∧
      ∀ r ∈ rs, c ≤ r.span.start ∧ r.align ∣ r.span.start := by
  induction rs generalizing i c with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, hs, ht⟩ := h
    obtain ⟨ord, bounds⟩ := ih ht
    have hc := hs ▸ le_alignUp c r.positive
    refine ⟨List.pairwise_cons.mpr ⟨fun t h => (bounds t h).1, ord⟩, ?_⟩
    intro t h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hc, hs ▸ Nat.dvd_mul_left _ _⟩
    · exact ⟨Nat.le_trans (Nat.le_trans hc (Nat.le_add_right ..)) (bounds t h).1, (bounds t h).2⟩

theorem fillFrom_fields (rs : List Row) (c hi : Nat) :
    (fillFrom c hi rs).filterMap Sum.getLeft? = rs := by
  have empty (lo hi : Nat) : (gap lo hi).filterMap Sum.getLeft? = [] := by
    unfold gap; split <;> simp
  induction rs generalizing c with
  | nil => exact empty _ _
  | cons r rs ih => simp [fillFrom, empty, ih]

end Silmaril.Proofs.Prelude.OffsetSet.Placement
