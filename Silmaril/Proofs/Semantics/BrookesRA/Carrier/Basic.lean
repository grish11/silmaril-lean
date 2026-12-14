module

public import Silmaril.Semantics.BrookesRA.Carrier.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V X : Type} {P : Frame L V → X → Prop}

theorem frame_countable [Finite L] [Countable V] : Countable (Frame L V) := by
  have : Countable (Message L V) := Function.Injective.countable
    (f := fun n : Message L V => (n.loc, n.val, n.start, n.view)) (by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
      simpa using h)
  apply Function.Injective.countable (f := fun s : Frame L V => (s.first, s.word, s.last))
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simpa using h

theorem countable_iff [Finite L] [Countable V] :
    (traces P).Countable ↔ (results P).Countable := by
  have := frame_countable (L := L) (V := V)
  constructor
  · intro h
    apply Set.Countable.mono _ (h.image Prod.snd)
    rintro x ⟨t, ht⟩
    exact ⟨(t, x), ht, rfl⟩
  · intro h
    apply Set.Countable.mono _ (Set.countable_univ.prod h)
    exact fun p hp => ⟨Set.mem_univ _, p.1, hp⟩

theorem saturate_small {M : Model} {R : Set X} (small : R.Countable)
    (bound : ∀ t x, P t x → x ∈ R) : (results (saturate M P)).Countable := by
  apply Set.Countable.mono _ small
  rintro x ⟨t, ht⟩
  exact close_least (Q := fun _ => x ∈ R) (fun s _ h => bound s x h)
    (fun _ _ h _ _ => h) ht

end Silmaril.Semantics.BrookesRA.Proofs
