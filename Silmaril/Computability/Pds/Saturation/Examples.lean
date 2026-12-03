module

public import Silmaril.Computability.Pds.Saturation.Thms

/-!
# A worked saturation

A one-rule alternating pushdown system, a target automaton for the single configuration
`⟨q₁, ε⟩`, and one round of saturation — run by computation, with the resulting automaton's
edges and the fixed point checked by `decide`.

`accepts_saturated` is the end of the chain: the system reaches the target set from
`⟨q₀, X⟩`, so by `accepts_of_reaches` the saturated automaton accepts that configuration.
The converse step — reading an acceptance back as a reachability — is the direction that is
**not** proved, so it cannot be used here.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Saturation.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

/-- The control locations of the system. -/
inductive Loc where
  /-- Where the system starts. -/
  | q₀
  /-- Where the target configuration sits. -/
  | q₁
  deriving DecidableEq, Repr

/-- The one stack symbol. -/
inductive Sym where
  /-- The only stack symbol. -/
  | X
  deriving DecidableEq, Repr

/-- The automaton needs no auxiliary states here. -/
inductive Aux where
  deriving DecidableEq, Repr

/-- `⟨q₀, X⟩ ↪ {⟨q₁, ε⟩}`: pop `X` and go to `q₁`, pushing nothing. -/
def rule : Rule Loc Sym := ⟨.q₀, .X, [⟨.q₁, []⟩]⟩

/-- The system with that single rule. -/
def system : System Loc Sym := ⟨[rule]⟩

/-- The target set is `{⟨q₁, ε⟩}`: the automaton with no edges whose only final state is the
root of `q₁`. -/
def targetAutomaton : Automaton (Loc ⊕ Aux) Sym :=
  { edges := [], final := [Sum.inl .q₁] }

/-- The states the construction ranges over: the two roots. -/
def states : List (Loc ⊕ Aux) := [Sum.inl .q₀, Sum.inl .q₁]

/-- The letters: the one stack symbol. -/
def letters : List Sym := [.X]

/-! ## One round, computed -/

/-- Checked by computation: the round proposes exactly the edge
`q₀ --X--> {q₁}`, which is what the saturation rule calls for — reading the rule's empty
replacement word from `q₁` leaves the obligation `{q₁}`. -/
example : satCandidates states system targetAutomaton
    = [⟨Sum.inl .q₀, .X, [Sum.inl .q₁]⟩] := by decide

/-- Checked: the obligation sets reading the empty word from the root of `q₁`. -/
example : leadSets targetAutomaton (Sum.inl Loc.q₁) [] = [[Sum.inl Loc.q₁]] := by decide

/-- The automaton after one round. -/
def saturated : Automaton (Loc ⊕ Aux) Sym := saturate states system targetAutomaton 1

/-- Checked: one round adds the one edge. -/
example : saturated.edges = [⟨Sum.inl .q₀, .X, [Sum.inl .q₁]⟩] := by decide

/-- Checked: a second round adds nothing, so one round is already the fixed point. -/
example : ∀ e ∈ (satStep states system saturated).edges, e ∈ saturated.edges := by decide

/-- …so the automaton after one round is saturated for the system. -/
theorem satClosed_saturated : SatClosed system saturated :=
  satClosed_of_satStep_subset (states := states) (by decide) (by decide) (by decide)

/-- Checked: the edge count is within the bound `|states| · |letters| · 2 ^ |states|`,
which is `2 · 1 · 4 = 8` here. -/
example : saturated.edges.length ≤
    states.length * (letters.length * 2 ^ states.length) := by decide

example : states.length * (letters.length * 2 ^ states.length) = 8 := by decide

/-! ## Reachability, and then acceptance -/

/-- The target set of the query, as a predicate on configurations. -/
def targetSet (c : Config Loc Sym) : Prop := configSet targetAutomaton c

/-- The system reaches the target set from `⟨q₀, X⟩` in one step. -/
theorem reaches_target : system.Reaches targetSet ⟨.q₀, [.X]⟩ := by
  refine System.Reaches.rule rule (by simp [system]) rfl [] rfl ?_
  intro tg htg
  obtain rfl : tg = ⟨Loc.q₁, []⟩ := by simpa [rule] using htg
  exact System.Reaches.leaf (Automaton.Accepts.nil (by simp [targetAutomaton]))

/-- **The end of the chain.** Since the system reaches the target set from `⟨q₀, X⟩` and the
automaton is saturated, the saturated automaton accepts that configuration — it accepts the
stack `X` from the root of `q₀`, along the edge the round added. -/
theorem accepts_saturated : configSet saturated ⟨Loc.q₀, [Sym.X]⟩ :=
  accepts_of_reaches satClosed_saturated (by decide) (by decide) (fun _ hc => hc)
    reaches_target

end Silmaril.Computability.Pds.Saturation.Examples
