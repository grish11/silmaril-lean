module

public import Silmaril.Semantics.BrookesRA.Trace.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Infimum.Basic

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V : Type} {s t : Frame L V} {xs ys w : Chronicle L V}

private theorem opening_wellFormed (hs : Valid s) : WellFormed (opening s.word) := by
  cases hw : s.word with
  | nil => exact (hs.nonempty hw).elim
  | cons p _ => exact (hs.steps p (by simp [hw])).1

-- Before the first left step, only the right steps and intervening gaps
-- contribute to memory growth.
private theorem opening_subset_left (sh : Brookes.Shuffle xs ys w)
    (hx : xs ≠ []) (h : WellFormed (opening xs))
    (steps : ∀ p ∈ ys, WellFormed p.1 ∧ WellFormed p.2 ∧ p.1 ⊆ p.2)
    (gaps : w.IsChain (fun p q => p.2 ⊆ q.1)) :
    WellFormed (opening w) ∧ opening w ⊆ opening xs := by
  induction sh with
  | nil => exact (hx rfl).elim
  | left p _ _ => exact ⟨h, fun _ hn => hn⟩
  | @right xs ys zs p rest ih =>
    cases zs with
    | nil => cases rest; exact (hx rfl).elim
    | cons q qs =>
      obtain ⟨hp, _, grow⟩ := steps p (by simp)
      obtain ⟨gap, tail⟩ := List.isChain_cons_cons.mp gaps
      have sub := (ih hx h (fun r hr => steps r (List.mem_cons_of_mem _ hr)) tail).2
      exact ⟨hp, fun _ hn => sub (gap (grow hn))⟩

theorem existsUnique_infAt_of_shuffle [Nontrivial L] (hs : Valid s) (ht : Valid t)
    (sh : Brookes.Shuffle s.word t.word w) (gaps : w.IsChain (fun p q => p.2 ⊆ q.1)) :
    ∃! c, infAt (opening w) s.first t.first c := by
  have h₁ := opening_wellFormed hs
  have h₂ := opening_wellFormed ht
  obtain ⟨h, sub₁⟩ := opening_subset_left sh hs.nonempty h₁ ht.steps gaps
  obtain ⟨_, sub₂⟩ := opening_subset_left sh.comm ht.nonempty h₂ hs.steps gaps
  exact existsUnique_infAt_of_subsets h h₁ h₂ sub₁ sub₂ hs.initial ht.initial

end Silmaril.Semantics.BrookesRA.Proofs
