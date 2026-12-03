module

public import Silmaril.Computability.Pds.Bridge.Defs
import Silmaril.Proofs.Computability.Pds.Bridge

public section

namespace Silmaril.Computability.Pds.Bridge

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

variable {Q T Γ : Type}

/-! ## The solver's states -/

theorem mem_solverStates_inl_iff {m : Alternating.Machine Q T Γ} {w : List T}
    {q : Q} {i : Nat} :
    (Sum.inl (q, i) : (Q × Nat) ⊕ Unit) ∈ solverStates m w ↔
      q ∈ m.controlStates ∧ i ≤ w.length :=
  Proofs.Computability.Pds.Bridge.mem_solverStates_inl_iff

theorem inr_mem_solverStates {m : Alternating.Machine Q T Γ} {w : List T} :
    (Sum.inr () : (Q × Nat) ⊕ Unit) ∈ solverStates m w :=
  Proofs.Computability.Pds.Bridge.inr_mem_solverStates

/-! ## The target automaton -/

section Target

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

omit [DecidableEq T] in
theorem mem_edges_targetAutomatonOf_iff {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} {e : Edge ((Q × Nat) ⊕ Unit) Γ} :
    e ∈ (targetAutomatonOf letters nilRoots anyRoots).edges ↔
      (∃ γ ∈ letters, e = ⟨Sum.inr (), γ, [Sum.inr ()]⟩) ∨
        ∃ r ∈ anyRoots, ∃ γ ∈ letters, e = ⟨Sum.inl r, γ, [Sum.inr ()]⟩ :=
  Proofs.Computability.Pds.Bridge.mem_edges_targetAutomatonOf_iff

omit [DecidableEq T] in
/-- The edge list is deduplicated, so it is nodup by construction. -/
theorem edges_nodup_targetAutomatonOf {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} :
    (targetAutomatonOf letters nilRoots anyRoots).edges.Nodup :=
  Proofs.Computability.Pds.Bridge.edges_nodup_targetAutomatonOf

omit [DecidableEq T] in
/-- **No edge leads into a control root.** Every obligation is the auxiliary accept-all
state, so the standard requirement of the construction holds by construction. -/
theorem noRootTargets_targetAutomatonOf {letters : List Γ}
    {nilRoots anyRoots : List (Q × Nat)} :
    NoRootTargets (targetAutomatonOf letters nilRoots anyRoots) :=
  Proofs.Computability.Pds.Bridge.noRootTargets_targetAutomatonOf

omit [DecidableEq T] in
/-- **The auxiliary state accepts every word**, provided the letters cover the stack
alphabet. -/
theorem accepts_inr {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hletters : ∀ γ : Γ, γ ∈ letters) (β : List Γ) :
    (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inr ()) β :=
  Proofs.Computability.Pds.Bridge.accepts_inr hletters β

omit [DecidableEq T] in
/-- **The denotation of the target automaton at a root.** A `nilRoots` root accepts exactly
the empty stack, an `anyRoots` root accepts every stack, and no other root accepts
anything. -/
theorem accepts_inl_iff {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    (hletters : ∀ γ : Γ, γ ∈ letters) {r : Q × Nat} {β : List Γ} :
    (targetAutomatonOf letters nilRoots anyRoots).Accepts (Sum.inl r) β ↔
      (r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots :=
  Proofs.Computability.Pds.Bridge.accepts_inl_iff hletters

/-! ## The root lists -/

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem mem_endRoots_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Q × Nat} :
    r ∈ endRoots m w ↔ r.1 ∈ m.controlStates ∧ r.2 = w.length :=
  Proofs.Computability.Pds.Bridge.mem_endRoots_iff

omit [DecidableEq T] [DecidableEq Γ] in
theorem mem_endRootsIn_iff {m : Alternating.Machine Q T Γ} {w : List T} {F : List Q}
    {r : Q × Nat} :
    r ∈ endRootsIn m w F ↔ r.1 ∈ m.controlStates ∧ r.1 ∈ F ∧ r.2 = w.length :=
  Proofs.Computability.Pds.Bridge.mem_endRootsIn_iff

theorem mem_vacuousRoots_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Q × Nat} :
    r ∈ vacuousRoots m w ↔
      r.1 ∈ m.controlStates ∧
        (⟨r.1, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal ∧ r.2 ≤ w.length :=
  Proofs.Computability.Pds.Bridge.mem_vacuousRoots_iff

/-! ## Exact denotation of the reduction's target set

Each mode's pair of root lists describes `Pds.target` **exactly at every root the solver can
look at** — which is what a finite automaton can achieve, since the target set itself holds
at every position above the word length and, through the empty universal group disjunct, at
every stack. -/

theorem char_emptyStack {m : Alternating.Machine Q T Γ} {w : List T} (r : Q × Nat)
    (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ endRoots m w ∧ β = []) ∨ r ∈ vacuousRoots m w) ↔
      target m w Config.EmptyStack ⟨r, β⟩ :=
  Proofs.Computability.Pds.Bridge.char_emptyStack r hr β

theorem char_finalState {m : Alternating.Machine Q T Γ} {w : List T} {F : List Q}
    (r : Q × Nat) (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ ([] : List (Q × Nat)) ∧ β = []) ∨ r ∈ endRootsIn m w F ++ vacuousRoots m w) ↔
      target m w (Config.FinalState {q | q ∈ F}) ⟨r, β⟩ :=
  Proofs.Computability.Pds.Bridge.char_finalState r hr β

theorem char_finalStateEmptyStack {m : Alternating.Machine Q T Γ} {w : List T}
    {F : List Q} (r : Q × Nat)
    (hr : (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w) (β : List Γ) :
    ((r ∈ endRootsIn m w F ∧ β = []) ∨ r ∈ vacuousRoots m w) ↔
      target m w (Config.FinalStateEmptyStack {q | q ∈ F}) ⟨r, β⟩ :=
  Proofs.Computability.Pds.Bridge.char_finalStateEmptyStack r hr β

/-! ## The bridge

Both forms of the generic statement: one taking a decidable check that a further round adds
nothing, and one taking the round bound of
`Saturation.satClosed_saturate_of_le`. The round bound is astronomically large, so only the
first can be run. -/

theorem acceptsWith_iff_decideAccepts_of_stable {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Pushdown.Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {n : Nat} (hstable : Stable m w (targetAutomatonOf letters nilRoots anyRoots) n) :
    decideAccepts m w (targetAutomatonOf letters nilRoots anyRoots) n = true ↔
      m.AcceptsWith accept w :=
  Proofs.Computability.Pds.Bridge.acceptsWith_iff_decideAccepts_of_stable hpop hletters
    hnil hany hchar hstable

theorem acceptsWith_iff_decideAccepts_of_bound {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {nilRoots anyRoots : List (Q × Nat)}
    {accept : Pushdown.Config Q T Γ → Prop} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters)
    (hnil : ∀ r ∈ nilRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hchar : ∀ r : Q × Nat, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w →
      ∀ β : List Γ,
        (((r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots) ↔ target m w accept ⟨r, β⟩))
    {n : Nat}
    (hn : (solverStates m w).length *
      (letters.length * 2 ^ (solverStates m w).length) ≤ n) :
    decideAccepts m w (targetAutomatonOf letters nilRoots anyRoots) n = true ↔
      m.AcceptsWith accept w :=
  Proofs.Computability.Pds.Bridge.acceptsWith_iff_decideAccepts_of_bound hpop hletters
    hnil hany hchar hn

/-! ### The three full-input acceptance modes

Under `PopsOne` and a covering letter list, each mode's decision is correct. -/

/-- **Acceptance by empty stack is decided.** -/
theorem acceptsWith_iff_decideEmptyStack {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters) {n : Nat}
    (hstable : Stable m w (targetEmptyStack m w letters) n) :
    decideEmptyStack m w letters n = true ↔ m.AcceptsWith Config.EmptyStack w :=
  Proofs.Computability.Pds.Bridge.acceptsWith_iff_decideEmptyStack hpop hletters hstable

/-- **Acceptance by final state is decided.** -/
theorem acceptsWith_iff_decideFinalState {m : Alternating.Machine Q T Γ} {w : List T}
    {letters : List Γ} {F : List Q} (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters)
    {n : Nat} (hstable : Stable m w (targetFinalState m w letters F) n) :
    decideFinalState m w letters F n = true ↔
      m.AcceptsWith (Config.FinalState {q | q ∈ F}) w :=
  Proofs.Computability.Pds.Bridge.acceptsWith_iff_decideFinalState hpop hletters hstable

/-- **Acceptance by final state and empty stack is decided.** -/
theorem acceptsWith_iff_decideFinalStateEmptyStack {m : Alternating.Machine Q T Γ}
    {w : List T} {letters : List Γ} {F : List Q} (hpop : PopsOne m)
    (hletters : ∀ γ : Γ, γ ∈ letters) {n : Nat}
    (hstable : Stable m w (targetFinalStateEmptyStack m w letters F) n) :
    decideFinalStateEmptyStack m w letters F n = true ↔
      m.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ F}) w :=
  Proofs.Computability.Pds.Bridge.acceptsWith_iff_decideFinalStateEmptyStack hpop hletters
    hstable

end Target

end Silmaril.Computability.Pds.Bridge
