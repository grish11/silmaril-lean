module

public import Silmaril.Semantics.Brookes.Thms
public import Silmaril.Semantics.BrookesRA.Memory.Thms

/-! Finite chronicles and delimiting views (§7.2). The result coordinate
is separate because every closure rule leaves it unchanged. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA

abbrev Chronicle (L V : Type) := Brookes.Trace (Memory L V)

structure Frame (L V : Type) where
  first : View L
  word : Chronicle L V
  last : View L

variable {L V : Type}

def opening (w : Chronicle L V) : Memory L V := (w.headD (∅, ∅)).1

def closing (w : Chronicle L V) : Memory L V := (w.getLastD (∅, ∅)).2

def own (w : Chronicle L V) (n : Message L V) : Prop :=
  ∃ s ∈ w, n ∈ s.2 ∧ n ∉ s.1

def environment (w : Chronicle L V) (n : Message L V) : Prop :=
  n ∈ closing w ∧ ¬ own w n

structure Valid (t : Frame L V) : Prop where
  nonempty : t.word ≠ []
  steps : ∀ s ∈ t.word, WellFormed s.1 ∧ WellFormed s.2 ∧ s.1 ⊆ s.2
  gaps : t.word.IsChain (fun s u => s.2 ⊆ u.1)
  initial : down t.first (opening t.word)
  final : down t.last (closing t.word)
  grows : t.first ≤ t.last
  bounds : ∀ n, own t.word n → t.first ≤ n.view ∧ n.view ≤ t.last ∧ t.first n.loc < n.time

/-- Singleton traces are the ground-result observation of §8.4. -/
def observes {X : Type} (P : Frame L V → X → Prop) (a : View L) (μ : Memory L V) (x : X) : Prop :=
  ∃ ρ b, P ⟨a, [(μ, ρ)], b⟩ x

end Silmaril.Semantics.BrookesRA
