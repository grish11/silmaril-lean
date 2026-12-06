module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

/-! # Owner-run provenance and parity

Upstream stitches a module with open conditionals from the runs of its plan (`Cond_plan`):
each branch from the run that owns it, the code outside every branch from the run owning
the enclosing scope (the primary run at the top level). This module states that shape
for a combined text module and checks it against per-run reference lowerings.

A **provenance** tree runs alongside a list of text fields, one `Piece` per field:
* `leaf r`: a field lowered by run `r`, neither a conditional nor a function holding a
  statement-level conditional;
* `cond (o, ps) e`: a field-level `(@if …)`, each side's owner from the plan and its
  fields' pieces;
* `func r nodes`: a function lowered by run `r`, with a `StmtNode` per statement-level
  `(@if …)` at its top level (each side's owner and its own nested nodes);
* `hole`: a piece off a run's chosen path, not lowered by that run.

A combined output has no holes. A run's **reference** lowering types only that run's
path: every piece on it is lowered by the run, every piece off it is a hole.

`checkOwnerParity` accepts a combined output only when every piece equals the same piece
of its owner's reference, compared as rendered Wax WAT. A field-level side's fields
belong to the side's owner, and a conditional's own node to the enclosing scope's run (the
primary run at the top level). A `leaf` may not cover a conditional or a function holding
a statement conditional. A function's code outside its statement conditionals (every side
emptied) is compared against the function's run. Each statement side is compared, as its
own shell (its nested sides emptied), against its owner's reference at the same address:
each level's node ordinal and side. A hole empties a side but never removes a node at its
own level, so addresses are stable through holes. Accounting is total: an uncovered
field or node, a hole in the combined output, a hole in an owner's reference where the
owner should have lowered the piece, a missing reference, a shape mismatch, or a
difference fails, with the reason. This is a comparison policy over rendered text, not
semantic equivalence. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Pipeline.Provenance

open Target Text

/-- The provenance of one side of a statement-level `(@if …)`: the run that lowered it
(`none`: a hole) and the `(@if …)` nodes directly in its content. -/
inductive StmtNode where
  | node (then_ : Option Nat × List StmtNode) (else_ : Option (Option Nat × List StmtNode))
  deriving Inhabited, Repr, BEq

/-- The provenance of one text field. -/
inductive Piece where
  /-- A field lowered by `run`: not a conditional, and not a function holding a
  statement-level conditional (those need `cond` and `func`). -/
  | leaf (run : Nat)
  /-- A function lowered by `run`, with the provenance of the statement-level `(@if …)`
  nodes at its top level (in order; nested ones inside their sides). -/
  | func (run : Nat) (nodes : List StmtNode)
  /-- A field-level `(@if …)`: each side's owner (`none`: a hole), from the plan, and its
  fields' pieces. -/
  | cond (then_ : Option Nat × List Piece) (else_ : Option (Option Nat × List Piece))
  | hole
  deriving Inhabited, Repr, BEq

/-- The owners a provenance records, in a canonical order: for each conditional (field
level or statement level), its then-side owner, the owners inside it, then its else-side
owner and the owners inside that; leaves contribute nothing. Compared with the same walk
over the plan's own items (`Pipeline.planOwners`), it anchors the labels to the plan. -/
partial def ownerSequence (ps : List Piece) : List (Option Nat) :=
  ps.flatMap fun
    | .cond (o, t) e => o :: ownerSequence t ++ ((e.map fun (eo, es) => eo :: ownerSequence es).getD [])
    | .func _ nodes => stmtOwners nodes
    | _ => []
where
  stmtOwners (ns : List StmtNode) : List (Option Nat) :=
    ns.flatMap fun
      | .node (o, t) e => o :: stmtOwners t ++ ((e.map fun (eo, es) => eo :: stmtOwners es).getD [])

/-- The shape of the conditionals a provenance (or a plan) records, with their owners:
`ownerSequence` without the flattening. It keeps what the vector drops:
* `field` and `stmt`: a field-level or a statement-level conditional;
* `body`: the statement conditionals of one function body, as a group;
* nesting: a conditional's children sit inside the side holding them;
* an absent else (`none`) apart from an empty one (`some (o, [])`).

The trees name positions, not source conditionals. Two sibling conditionals of the same
shape and owners give the same tree in either order: their labels agree. Which source
conditional sits at a position is not checked here, and nothing proves it:
* a `Piece` carries no source span;
* `Lower.reorderGuardedNeeded` only detects the import reordering (`reorderGuarded`), not
  any other change of order;
* a function's `StmtNode`s are rebuilt from the plan's source items (`Lower.stmtNodes`),
  so for statement conditionals the comparison is source against source (their grouping
  per function), not evidence about the lowered output's order.

A global initializer's conditionals (a `.body 0` item) have no piece; owner-mode lowering
refuses them before any provenance is formed. -/
inductive OwnerTree where
  | field (then_ : Option Nat × List OwnerTree) (else_ : Option (Option Nat × List OwnerTree))
  | stmt (then_ : Option Nat × List OwnerTree) (else_ : Option (Option Nat × List OwnerTree))
  | body (conds : List OwnerTree)
  deriving Inhabited, Repr, BEq

/-- The owner tree of a provenance. A function without statement conditionals, a leaf
and a hole contribute nothing, as they hold no conditional. -/
partial def ownerTree (ps : List Piece) : List OwnerTree :=
  ps.flatMap fun
    | .cond (o, t) e => [.field (o, ownerTree t) (e.map fun (eo, es) => (eo, ownerTree es))]
    | .func _ [] => []
    | .func _ nodes => [.body (stmtTree nodes)]
    | _ => []
where
  stmtTree (ns : List StmtNode) : List OwnerTree :=
    ns.map fun
      | .node (o, t) e => .stmt (o, stmtTree t) (e.map fun (eo, es) => (eo, stmtTree es))

/-- A run's reference lowering: its fields and their provenance. -/
abbrev Reference := List Text.ModuleField × List Piece

/-- The statement-level `(@if …)` nodes at the top level of a sequence: inside blocks,
loops and other control, but not inside another `(@if …)`'s sides. A node's sides are
its own level. Holes empty a side's content but never remove a node at its own level, so
an address (each level's ordinal and side) is stable through holes. -/
partial def levelNodes (is : List TInstr) : List (List TInstr × Option (List TInstr)) :=
  is.flatMap go
where
  go : TInstr → List (List TInstr × Option (List TInstr))
    | .ifAnnotation _ t e => [(t, e)]
    | .block _ _ b | .loop _ _ b | .tryTable _ _ _ b => b.flatMap go
    | .if _ _ a b => a.flatMap go ++ b.flatMap go
    | .try _ _ b cs ca => b.flatMap go ++ cs.flatMap (·.2.flatMap go) ++ (ca.map (·.flatMap go)).getD []
    | .hinted _ i => go i
    | _ => []

/-- The sequence with every statement-level `(@if …)` side emptied: the shell of the
current level. -/
partial def maskBranches (is : List TInstr) : List TInstr :=
  is.map go
where
  go : TInstr → TInstr
    | .ifAnnotation c _ e => .ifAnnotation c [] (e.map fun _ => [])
    | .block l t b => .block l t (b.map go)
    | .loop l t b => .loop l t (b.map go)
    | .tryTable l t cs b => .tryTable l t cs (b.map go)
    | .if l t a b => .if l t (a.map go) (b.map go)
    | .try l t b cs ca => .try l t (b.map go) (cs.map fun (x, b) => (x, b.map go)) (ca.map (·.map go))
    | .hinted h i => .hinted h (go i)
    | i => i

/-- A field rendered as Wax WAT, the unit of comparison. -/
def render (f : Text.ModuleField) : Except String String :=
  Wat.renderModule .wax { fields := [f] }

/-- An instruction sequence rendered as Wax WAT, inside an otherwise empty function. -/
def renderSeq (is : List TInstr) : Except String String :=
  render (.func none ⟨none, none⟩ [] is [] none)

/-- The function field's body, or a shape error. -/
def body? (where_ : String) : Text.ModuleField → Except String (List TInstr)
  | .func _ _ _ b _ _ => pure b
  | _ => throw s!"{where_}: expected a function field"

/-- The side at `address` (each level's node ordinal and side) of a body with statement
provenance `nodes`: its content, its owner, and its own nodes. -/
def navigate (where_ : String) (run : Nat) (body : List TInstr) (nodes : List StmtNode)
    (address : List (Nat × Bool)) : Except String (List TInstr × Option Nat × List StmtNode) := do
  let mut cur := body
  let mut ns := nodes
  let mut own : Option Nat := none
  for (j, side) in address do
    let some (t, e) := (levelNodes cur)[j]? | throw s!"{where_}: no statement conditional {j} at this level"
    let some (.node tp ep) := ns[j]? | throw s!"{where_}: no provenance for statement conditional {j}"
    if side then
      cur := t; own := tp.1; ns := tp.2
    else
      match e, ep with
      | some e, some ep => cur := e; own := ep.1; ns := ep.2
      | _, _ => throw s!"{where_}: statement conditional {j} has no else-side"
    -- Every side on the path, ancestors included, must be one the run selected itself.
    unless own == some run do
      throw s!"{where_}: run {run}'s reference did not select the side at {(j, side)} on this path"
  return (cur, own, ns)

/-- A reference lookup: each run's fields and pieces at the current position. -/
abbrev Refs := Nat → Except String Reference

/-- The references one level down, inside the then-side (`side = true`) or the else-side
of the conditional at index `i`. A reference whose side there is a hole has no fields
and no pieces. -/
def descend (refs : Refs) (i : Nat) (side : Bool) : Refs := fun r => do
  let (fs, ps) ← refs r
  let sideName := if side then "then" else "else"
  -- The side must be one run `r` lowered itself: not a hole, not another run's.
  let own (o : Option Nat) : Except String Unit :=
    unless o == some r do
      throw s!"run {r}'s reference has a hole or another run's {sideName}-side at field {i}"
  match fs[i]?, ps[i]? with
  | some (.moduleIf _ t e), some (.cond tp ep) =>
    if side then do own tp.1; pure (t, tp.2) else
      match e, ep with
      | some e, some ep => do own ep.1; pure (e, ep.2)
      | _, _ => throw s!"run {r}'s reference has no else-side at field {i}"
  | some (.moduleIf ..), some _ => throw s!"run {r}'s reference has no conditional piece at field {i}"
  | _, _ => throw s!"run {r}'s reference has no conditional at field {i}"

/-- Check the statement-level `(@if …)` nodes of `cur` (the content at `address` of the
function at field `i`), with provenance `nodes`, each side against its owner's
reference: only the side's own shell (its nested sides emptied) is compared; the nested
sides are checked against their own owners. -/
partial def checkStmts (refs : Refs) (at_ : String) (i : Nat) (address : List (Nat × Bool))
    (cur : List TInstr) (nodes : List StmtNode) : Except String Unit := do
  let ln := levelNodes cur
  unless ln.length == nodes.length do
    throw s!"{at_}: {ln.length} statement conditionals at this level but {nodes.length} provenance nodes"
  for (((t, e), .node tp ep), j) in (ln.zip nodes).zipIdx do
    let side (content : List TInstr) (owner : Option Nat) (nested : List StmtNode) (isThen : Bool) :
        Except String Unit := do
      let addr := address ++ [(j, isThen)]
      let where_ := s!"{at_} statement {addr}"
      let some o := owner | throw s!"{where_}: a hole in the combined output"
      let (rfs, rps) ← refs o
      let (some rf, some rp) := (rfs[i]?, rps[i]?) | throw s!"{where_}: run {o}'s reference has no field here"
      let .func _ rnodes := rp | throw s!"{where_}: run {o}'s reference has no function piece here"
      let rbody ← body? where_ rf
      -- Sibling alignment: the owner's reference has the same statement conditionals at
      -- this level as the combined output, so the ordinal addresses the same node.
      let rparent ← if address.isEmpty then pure rbody else
        (·.1) <$> navigate s!"{where_} in run {o}'s reference" o rbody rnodes address
      unless (levelNodes rparent).length == ln.length do
        throw s!"{where_}: run {o}'s reference has {(levelNodes rparent).length} statement conditionals at this level, the combined output {ln.length}"
      let (rcontent, rown, _) ← navigate s!"{where_} in run {o}'s reference" o rbody rnodes addr
      unless rown == some o do throw s!"{where_}: run {o}'s reference did not lower this side itself"
      unless (← renderSeq (maskBranches content)) == (← renderSeq (maskBranches rcontent)) do
        throw s!"{where_}: differs from run {o}'s reference"
      checkStmts refs at_ i addr content nested
    side t tp.1 tp.2 true
    match e, ep with
    | some e, some ep => side e ep.1 ep.2 false
    | none, none => pure ()
    | _, _ => throw s!"{at_}: statement conditional {j}: provenance and body disagree on the else-side"

/-- Check the fields `fs` with provenance `ps` against the references. `scope` is the run
owning these fields: the primary run at the top level, a side's owner inside it. Every
piece here must belong to `scope`. -/
partial def checkFields (refs : Refs) (scope : Nat) (where_ : String) (fs : List Text.ModuleField)
    (ps : List Piece) : Except String Unit := do
  unless fs.length == ps.length do
    throw s!"{where_}: {fs.length} fields but {ps.length} pieces: provenance does not account for every field"
  for ((f, p), i) in (fs.zip ps).zipIdx do
    let at_ := s!"{where_} field {i}"
    let refField (r : Nat) : Except String (Text.ModuleField × Piece) := do
      let (rfs, rps) ← refs r
      unless rfs.length == fs.length && rps.length == fs.length do
        throw s!"{at_}: run {r}'s reference has another shape ({rfs.length} fields)"
      match rfs[i]?, rps[i]? with
      | some rf, some rp => pure (rf, rp)
      | _, _ => throw s!"{at_}: run {r}'s reference has no field here"
    let scopeOnly (r : Nat) : Except String Unit :=
      unless r == scope do
        throw s!"{at_}: attributed to run {r} inside a scope owned by run {scope}"
    match p with
    | .hole => throw s!"{at_}: a hole in the combined output"
    | .leaf r =>
      scopeOnly r
      if f matches .moduleIf .. then
        throw s!"{at_}: a leaf cannot cover a conditional; its sides need their own owners"
      if let .func _ _ _ b _ _ := f then
        unless (levelNodes b).isEmpty do
          throw s!"{at_}: a leaf cannot cover a function holding statement conditionals"
      let (rf, rp) ← refField r
      unless rp matches .leaf _ do throw s!"{at_}: run {r}'s reference did not lower this piece itself"
      if let .leaf rr := rp then
        unless rr == r do throw s!"{at_}: run {r}'s reference attributes this piece to run {rr}"
      unless (← render f) == (← render rf) do throw s!"{at_}: differs from run {r}'s reference"
    | .cond tp ep =>
      let .moduleIf c t e := f | throw s!"{at_}: provenance says a conditional, the field is not one"
      -- The conditional's own node belongs to this scope's run.
      let (rf, rp) ← refField scope
      let .moduleIf rc _ re := rf | throw s!"{at_}: run {scope}'s reference has no conditional here"
      unless rp matches .cond .. do throw s!"{at_}: run {scope}'s reference has no conditional piece here"
      unless (← render (.moduleIf c [] (e.map fun _ => []))) == (← render (.moduleIf rc [] (re.map fun _ => []))) do
        throw s!"{at_}: the condition differs from run {scope}'s reference"
      -- Each side is checked against its owner's reference, even when it is empty: the
      -- owner must have lowered that side itself, with the same number of fields.
      let sideCheck (side : Bool) (owner : Option Nat) (sfs : List Text.ModuleField) (sps : List Piece) :
          Except String Unit := do
        let name := s!"{at_} {if side then "then" else "else"}"
        let some o := owner | throw s!"{name}: a hole in the combined output"
        let (rfs, rps) ← descend refs i side o
        unless rfs.length == sfs.length && rps.length == sfs.length do
          throw s!"{name}: run {o}'s reference has another shape ({rfs.length} fields)"
        checkFields (descend refs i side) o name sfs sps
      sideCheck true tp.1 t tp.2
      match e, ep with
      | some e, some ep => sideCheck false ep.1 e ep.2
      | none, none => pure ()
      | _, _ => throw s!"{at_}: provenance and field disagree on the else-side"
    | .func r nodes =>
      scopeOnly r
      let b ← body? at_ f
      let (rf, rp) ← refField r
      let .func rr _ := rp | throw s!"{at_}: run {r}'s reference did not lower this function itself"
      unless rr == r do throw s!"{at_}: run {r}'s reference attributes the function to run {rr}"
      let rb ← body? at_ rf
      let mask (g : Text.ModuleField) (bb : List TInstr) : Text.ModuleField := match g with
        | .func id ty ls _ ex pr => .func id ty ls (maskBranches bb) ex pr
        | g => g
      unless (← render (mask f b)) == (← render (mask rf rb)) do
        throw s!"{at_}: the code outside the statement conditionals differs from run {r}'s reference"
      checkStmts refs at_ i [] b nodes

/-- **Owner-run parity**: the combined fields `fs` (provenance `ps`) against the references
(`refs r`: run `r`'s fields and provenance), the top level owned by run `0`. -/
def checkOwnerParity (refs : Nat → Option Reference) (fs : List Text.ModuleField) (ps : List Piece) :
    Except String Unit :=
  checkFields (fun r => match refs r with
    | some x => pure x
    | none => throw s!"no reference lowering for run {r}") 0 "top level" fs ps

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance
