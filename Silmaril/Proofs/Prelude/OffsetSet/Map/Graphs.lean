module

public import Silmaril.Prelude.OffsetSet.Map.Defs

/-! Membership, reconstruction and injectivity for the two finite graph conventions. -/

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Map

open Silmaril.OffsetSet

theorem mem_partial (f : PartialMap) (s : Span) :
    s ∈ offsets f ↔ f.lookup s.start = some s.length := by
  change s ∈ partialGraph f ↔ _
  rw [partialGraph, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨n, hn⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    simp [hn]
  · intro h
    exact ⟨s.start, Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h), by simp [h]⟩

theorem mem_support (f : Nat →₀ Nat) (s : Span) :
    s ∈ offsets f ↔ f s.start = s.length ∧ 0 < s.length := by
  change s ∈ supportGraph f ↔ _
  rw [supportGraph, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
  · rintro ⟨h, pos⟩
    exact ⟨s.start, Finsupp.mem_support_iff.mpr (h.symm ▸ pos.ne'), by rw [h]⟩

theorem lookup_ofSpans (xs : List Span) (h : RightUnique xs) (s : Span) :
    (partialMapOfSpans xs).lookup s.start = some s.length ↔ s ∈ xs := by
  induction xs with
  | nil => simp [partialMapOfSpans]
  | cons t xs ih =>
    have tail : RightUnique xs :=
      ⟨fun ha hb => h.unique (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩
    rw [partialMapOfSpans]
    by_cases eq : s.start = t.start
    · rw [eq, Finmap.lookup_insert, Option.some.injEq]
      constructor
      · intro len
        have : s = t := by cases s; cases t; grind
        exact this.symm ▸ List.mem_cons_self
      · intro hs
        exact congrArg Span.length (h.unique List.mem_cons_self hs eq.symm)
    · rw [Finmap.lookup_insert_of_ne _ eq, ih tail, List.mem_cons]
      exact ⟨Or.inr, fun h => h.resolve_left (fun e => eq (congrArg Span.start e))⟩

theorem partial_ext {f g : PartialMap} (e : offsets f = offsets g) : f = g := by
  apply Finmap.ext_lookup
  intro i
  have h (n : Nat) : f.lookup i = some n ↔ g.lookup i = some n :=
    (mem_partial f ⟨i, n⟩).symm.trans ((Set.ext_iff.mp e _).trans (mem_partial g ⟨i, n⟩))
  cases hf : f.lookup i with
  | some n => exact ((h n).mp hf).symm
  | none =>
    cases hg : g.lookup i with
    | none => rfl
    | some n => simpa [hf] using (h n).mpr hg

theorem finsupp_ext {f g : Nat →₀ Nat} (e : offsets f = offsets g) : f = g := by
  apply Finsupp.ext
  intro i
  have h (n : Nat) : (f i = n ∧ 0 < n) ↔ (g i = n ∧ 0 < n) :=
    (mem_support f ⟨i, n⟩).symm.trans ((Set.ext_iff.mp e _).trans (mem_support g ⟨i, n⟩))
  have := h (f i)
  have := h (g i)
  omega

end Silmaril.Proofs.Prelude.OffsetSet.Map
