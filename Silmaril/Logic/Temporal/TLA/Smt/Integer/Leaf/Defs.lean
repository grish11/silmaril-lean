module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Defs

/-! # A scoped `BY ONLY` leaf of an integer TLA+ theorem

The typed integer bridge certifies an `Obligation`: every listed hypothesis is a premise. A
TLA+ proof leaf `BY ONLY f₁, …, fₙ` may use fewer facts than its theorem states. This module
selects, from a theorem's context, exactly the facts such a leaf can use, so that typing,
encoding and certificates see only those.

**Two contexts.** The *syntactic domain context* of a theorem is every constant it can name:
module `CONSTANT`s and the theorem's `NEW` declarations. Resolution and level checking need
all of it, and it is not a list of facts. The *usable fact context* of a leaf is the list of
formulas the leaf may assume. For `BY ONLY` it consists of

* each cited fact: a labelled hypothesis `T!lab` of the theorem `T` being proved, or a
  named module `ASSUME` that precedes `T`;
* the domain formula `c \in S` of each `NEW c \in S` of `T`, which stays usable under `ONLY`.

Unlabelled hypotheses, uncited hypotheses and assumptions, and unnamed assumptions are not
usable. This follows TLA+2 §§7.2.2, 7.3 and 7.4.1, as `ProofFrontEnd` already does: the
hypotheses of a named theorem are usable only by citation, `ONLY` drops everything except
the cited facts, and declaration domains survive `ONLY` (tlapm's `Forget` at the pinned
commit hides facts, not declaration domains).

`Integer.context`, which assigns sorts, reads only the obligation it is given. `obligation`
passes it the usable fact context, so a constant typed only by an uncited `x \in Int` has no
sort and the leaf is refused.

**What cannot be expressed.** A `Citation` names only a labelled hypothesis of the theorem
or a named assumption. A citation of an earlier theorem (an unproved statement here), a
proof step, a definition (`DEF`), and leaves that are `OBVIOUS`, `OMITTED`, missing, plain
`BY` or structured have no representation; the source front end reports them as
unresolved. A citation must name exactly one fact (`check`), so a misspelt or missing label
is an error rather than a silently smaller context.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf

open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)

universe u

/-- How a fact of a theorem's context can become usable at a `BY ONLY` leaf. -/
inductive Origin where
  /-- The domain formula of `NEW c \in S`: usable under `ONLY`. -/
  | domain
  /-- A hypothesis of the theorem, with its label if it has one. Usable when cited as
  `T!label`. -/
  | hypothesis (label : Option String)
  /-- A module `ASSUME` preceding the theorem, with its name if it has one. Usable when
  cited by name. -/
  | assumption (name : Option String)
  deriving DecidableEq, Repr

/-- A formula of a theorem's context and how it can be used. -/
structure Fact where
  origin : Origin
  term : Term
  deriving Repr

/-- A named theorem: its context in source order (preceding module assumptions, then its own
hypotheses) and its goal. -/
structure Statement where
  name : String
  facts : List Fact
  goal : Term
  deriving Repr

/-- The theorem's judgment: every fact of its context is a premise. -/
def Statement.obligation (s : Statement) : Obligation := ⟨s.facts.map (·.term), s.goal⟩

/-- A citation of a `BY ONLY` leaf. -/
inductive Citation where
  /-- `owner!label`, a labelled hypothesis of the theorem `owner`. -/
  | hypothesis (owner label : String)
  /-- A named module assumption. -/
  | assumption (name : String)
  deriving DecidableEq, Repr

/-- The citation names this fact of the statement. -/
def Citation.names (s : Statement) : Citation → Fact → Bool
  | .hypothesis owner label, f => owner == s.name && f.origin == .hypothesis (some label)
  | .assumption name, f => f.origin == .assumption (some name)

/-- A `BY ONLY` leaf that proves the goal of `statement` from `citations`. -/
structure ByOnly where
  statement : Statement
  citations : List Citation
  deriving Repr

/-- A fact is usable when it is a declaration domain or a cited fact. -/
def ByOnly.isUsable (leaf : ByOnly) (f : Fact) : Bool :=
  f.origin == .domain || leaf.citations.any (·.names leaf.statement f)

/-- The usable fact context, in source order. -/
def ByOnly.usable (leaf : ByOnly) : List Fact := leaf.statement.facts.filter leaf.isUsable

inductive Error where
  /-- The citation names no fact, for example a missing label or a hypothesis of another
  theorem. -/
  | unresolved (citation : Citation)
  /-- The citation names more than one fact. -/
  | ambiguous (citation : Citation)
  /-- The encoder refused the usable obligation. -/
  | encoding (error : Integer.Error)
  deriving DecidableEq, Repr

/-- Each citation names exactly one fact. -/
def ByOnly.check (leaf : ByOnly) : Except Error Unit :=
  leaf.citations.forM fun c =>
    match (leaf.statement.facts.filter (c.names leaf.statement)).length with
    | 1 => .ok ()
    | 0 => .error (.unresolved c)
    | _ => .error (.ambiguous c)

/-- The leaf's obligation: the usable fact context and the theorem's goal. -/
def ByOnly.obligation (leaf : ByOnly) : Except Error Obligation := do
  leaf.check
  return ⟨leaf.usable.map (·.term), leaf.statement.goal⟩

/-- The leaf's judgment: the usable facts entail the goal, in one policy. -/
def ByOnly.Valid (leaf : ByOnly) (policy : Policy.{u}) : Prop :=
  ∀ v : Valuation Value.{u}, (∀ f ∈ leaf.usable, Holds policy v f.term) →
    Holds policy v leaf.statement.goal

/-- Admit the leaf's obligation with the typed encoder. -/
def ByOnly.admit (leaf : ByOnly) : Except Error Admitted := do
  let o ← leaf.obligation
  (Integer.admit o).mapError .encoding

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf
