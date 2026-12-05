module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

/-! # Contracts for pruned representative search

These theorems deliberately do not mention `evalPartial`. A later Conditions
follow-up can instantiate `fixedSound` with its total evaluator and
`evalPartial_sound`. The search itself supplies ordered contiguous blocks. -/

namespace Silmaril.Wasm.Wax.Full.Conditions

abbrev Vector (α : Type) (β : Type) := α → β

def FixedOutcome {α β : Type} (outcome : Vector α β) (block : List α) (v : β) : Prop :=
  block ≠ [] ∧ ∀ x ∈ block, outcome x = v

theorem fixedOutcome_head {α β : Type} (outcome : Vector α β) {block : List α} {v : β}
    (h : FixedOutcome outcome block v) : outcome (block.head h.1) = v := by
  exact h.2 _ (List.head_mem h.1)

def FixedSound {α β : Type} (outcome : Vector α β)
    (suffix : List α) (v : β) : Prop :=
  ∀ x ∈ suffix, outcome x = v

theorem prune_sound {α β : Type} (outcome : Vector α β)
    {suffix : List α} {v : β}
    (hfixed : FixedSound outcome suffix v) :
    ∀ x ∈ suffix, outcome x = v := by
  exact hfixed

theorem prune_first {α β : Type} (outcome : Vector α β)
    {suffix : List α} {v : β} (hne : suffix ≠ [])
    (hfixed : FixedSound outcome suffix v) :
    outcome (suffix.head hne) = v := by
  exact hfixed _ (List.head_mem hne)

def OrderedBlocks {α : Type} (blocks : List (List α)) : Prop :=
  blocks.all (· ≠ [])

def Work {α : Type} (blocks : List (List α)) : Nat := blocks.length

theorem work_le_exhaustive {α : Type} {blocks : List (List α)}
    (hblocks : OrderedBlocks blocks) : Work blocks ≤ (List.flatten blocks).length := by
  induction blocks with
  | nil => simp [Work]
  | cons block rest ih =>
    simp only [OrderedBlocks, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hblocks
    have hb : block ≠ [] := hblocks.1
    have hr : OrderedBlocks rest := by
      simpa [OrderedBlocks] using hblocks.2
    have hlen : 0 < block.length := List.length_pos_iff.mpr hb
    simp only [Work, List.length_flatten] at ih
    have hrest := ih hr
    simp only [Work, List.length_cons, List.length_flatten, List.map_cons, List.sum_cons]
    omega

/- The parity relation is the composition boundary. The exhaustive search and
the pruned search agree whenever both provide the same first unique vectors. -/
def FirstUniqueVectors {α β : Type} [BEq β] (outcome : Vector α β)
    (exhaustive pruned : List α) : Prop :=
  pruned.map outcome = (exhaustive.map outcome).eraseDups

theorem parity_when_both_finish {α β : Type} [BEq β]
    (outcome : Vector α β) {exhaustive pruned : List α}
    (hparity : FirstUniqueVectors outcome exhaustive pruned) :
    pruned.map outcome = (exhaustive.map outcome).eraseDups :=
  hparity

theorem budget_exit_is_search_work {α : Type}
    {blocks : List (List α)} {budget : Nat}
    (hbudget : budget < Work blocks) : Work blocks > budget := by
  exact hbudget

end Silmaril.Wasm.Wax.Full.Conditions
