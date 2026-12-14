module

public import Silmaril.Prelude.OffsetSet.Named.Defs

public section

namespace Silmaril.Proofs.Prelude.OffsetSet.Named

open Silmaril.OffsetSet Silmaril.OffsetSet.Named

variable {L : Type*}

theorem owns_iff (A : Set (Row L)) :
    Owns A ↔ PairwiseDisjoint (erase A) ∧ UniquePositiveLabels A := by
  constructor
  · intro h
    refine ⟨Owns.disjoint h, ?_⟩
    intro l k s hl hk pos
    have start : s.start ∈ bytes s := by simp [bytes, Span.stop, pos]
    exact congrArg Prod.fst (h hl hk start start)
  · rintro ⟨d, u⟩ ⟨l, s⟩ ⟨k, t⟩ i hl hk hs ht
    have eq : s = t := d.unique ⟨l, hl⟩ ⟨k, hk⟩ hs ht
    subst t
    have pos : 0 < s.length := by
      change s.start ≤ i ∧ i < s.start + s.length at hs
      omega
    exact congrArg (·, s) (u hl hk pos)

private theorem no_common {a b : Span} {i : Nat} (h : separate a b)
    (x : i ∈ bytes a) (y : i ∈ bytes b) : False := by
  unfold separate Span.stop at h
  change a.start ≤ i ∧ i < a.start + a.length at x
  change b.start ≤ i ∧ i < b.start + b.length at y
  omega

theorem owns_of_separate (xs : List (Row L)) (h : (xs.map Prod.snd).Pairwise separate) :
    Owns (listRows xs) := by
  induction xs with
  | nil => intro p _ _ hp; exact (List.not_mem_nil hp).elim
  | cons a xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    intro p q i hp hq ip iq
    rcases List.mem_cons.mp hp with rfl | ps <;> rcases List.mem_cons.mp hq with rfl | qs
    · rfl
    · exact (no_common (first _ (List.mem_map.mpr ⟨q, qs, rfl⟩)) ip iq).elim
    · exact (no_common (first _ (List.mem_map.mpr ⟨p, ps, rfl⟩)) iq ip).elim
    · exact ih rest ps qs ip iq

end Silmaril.Proofs.Prelude.OffsetSet.Named
