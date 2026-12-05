module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Defs

/-! # The integer lowering profile of the shared proof front end

`profile` is the opt-in `ProofFrontEnd.LoweringProfile` of the typed integer bridge:
`EXTENDS` may name only the pinned `Naturals` and `Integers` (`Source.imports`), names
resolve against the attested signatures (`IntegerSource.inputs`), and each projected
formula is level-checked and lowered by `IntegerSource.lowerState`. `prepare` runs
`ProofFrontEnd.prepareLeafWith` with it: the shared front end projects the module, admits
the theorem's own `NEW c \in S` as declaration domains, resolves the leaf's citations with
its `Names` and selects its usable facts with its `Scope` and `resolveLeaf`. That stage is
compiled code, and a client quotes its result (`Resolved`).

`toLeaf` is the adapter the kernel evaluates on the quoted result. It accepts exactly a
`BY ONLY f₁, …, fₙ` leaf without `DEF` whose citations name a labelled hypothesis of the
theorem or a named module assumption, and returns the typed seam's `Leaf.ByOnly`. It
refuses, never weakens:

* every other leaf status (`OMITTED`, `OBVIOUS`, a missing proof, plain `BY`, `DEF`):
  `Error.status`;
* a citation of anything but the theorem's own hypotheses and assumptions, for example an
  earlier theorem: `Error.citation`. This profile proves no other statement;
* a selection that differs from the shared `LeafScope.usableFacts` rule, which `ByOnly`
  uses: `Error.selection`. The front end's usable facts and the kernel's must be the same
  facts, so the certificate's obligation is the leaf the front end resolved.

Typing, encoding and the certificate binding are those of `Leaf`: `ByOnly.obligation`
contains only the usable facts, and a `Leaf.Certificate` is bound to exactly it.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile

open Resolution DataElab
open ProofFrontEnd (FactRef ProfiledLeaf)
open LeafScope (Citation)
open Smt.Integer.Leaf (ByOnly)

/-! `ProofFrontEnd` derives these instances without exposing their bodies, so the kernel
cannot evaluate them on quoted data. The adapter uses structurally equal, exposed copies,
derived again here at a higher priority. -/

deriving instance DecidableEq for ProofFrontEnd.StepName
deriving instance DecidableEq for ProofFrontEnd.FactRef
deriving instance DecidableEq for ProofFrontEnd.Unresolved

attribute [instance high] instDecidableEqStepName instDecidableEqFactRef
  instDecidableEqUnresolved

/-- The pinned integer modules and their lowering. -/
def profile : ProofFrontEnd.LoweringProfile Term where
  imports := Source.imports
  inputs := IntegerSource.inputs
  lower registry maxDepth id :=
    ((IntegerSource.lowerState registry maxDepth id).map (·.term)).mapError reprStr

/-- A leaf as the shared front end resolves it under the integer profile. -/
abbrev Resolved := ProfiledLeaf Term

/-- Resolve the proof leaf of the theorem `name` with the shared front end. -/
def prepare (text : String) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except ProofFrontEnd.ProfileDiagnostic Resolved :=
  ProofFrontEnd.prepareLeafWith profile text name maxDepth

inductive Error where
  /-- Not a `BY ONLY` leaf without `DEF`. -/
  | status (status : ProofFrontEnd.Unresolved)
  /-- A cited fact that is not a hypothesis or a named assumption of the theorem's context. -/
  | citation (fact : FactRef)
  /-- The front end's usable facts are not those of `LeafScope.usableFacts`. -/
  | selection
  deriving DecidableEq, Repr

/-- The typed seam's name for a fact the front end resolved. -/
def citation (resolved : Resolved) : FactRef → Except Error Citation
  | .hypothesis label => .ok (.hypothesis resolved.name label)
  | fact@(.assumption _) =>
    match resolved.context.find? (·.ref == some fact) with
    | some ⟨_, .assumption (some name), _⟩ => .ok (.assumption name)
    | _ => .error (.citation fact)
  | fact => .error (.citation fact)

/-- The `BY ONLY` leaf the front end resolved, checked against the shared selection. -/
def toLeaf (resolved : Resolved) : Except Error ByOnly := do
  let .byFacts true cited [] := resolved.status | throw (.status resolved.status)
  let citations ← cited.mapM (citation resolved)
  let kept := LeafScope.usableFacts (·.origin) true resolved.name citations resolved.context
  let usable := resolved.usable.eraseDups
  unless kept.length == usable.length &&
      kept.all (fun fact => fact.ref.any usable.contains) &&
      usable.all (fun ref => kept.any (·.ref == some ref)) do
    throw .selection
  return ⟨⟨resolved.name, resolved.context.map fun fact => ⟨fact.origin, fact.formula⟩,
    resolved.goal⟩, citations⟩

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile
