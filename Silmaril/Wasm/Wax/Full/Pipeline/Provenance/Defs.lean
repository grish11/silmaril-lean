module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

/-! # Owner-run provenance and parity

Upstream stitches a module with open conditionals from the runs of its plan (`Cond_plan`):
each branch from the run that owns it, the code outside every branch from the run owning
the enclosing scope (the primary run at the top level). This module states that shape
for a combined text module and checks it against per-run reference lowerings.

A **provenance** tree runs alongside a list of text fields, one `Piece` per field:
* `leaf r`: a field lowered by run `r`;
* `cond t e`: a field-level `(@if …)`, its branches' fields with their own pieces;
* `func r owners`: a function lowered by run `r`, with the owner of each side of each
  statement-level `(@if …)` in its body, in pre-order (`none`: a hole);
* `hole`: a piece off a run's chosen path, not lowered by that run.

A combined output has no holes. A run's **reference** lowering types only that run's
path: every piece on it is lowered by the run, every piece off it is a hole.

`checkOwnerParity` accepts a combined output only when every piece equals the same piece
of its owner's reference, compared as rendered Wax WAT: a field by itself; a function's
code outside its statement branches with those branches emptied (against the run owning
the function); each statement branch on its own (against the branch's owner). Every piece
is accounted for; a hole in the combined output, a hole in an owner's reference where the
owner should have lowered the piece, a missing reference, a shape mismatch, or a
difference fails, with the reason. This is a comparison policy over rendered text, not
semantic equivalence. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Pipeline.Provenance

open Target Text

/-- The provenance of one text field. -/
inductive Piece where
  | leaf (run : Nat)
  | func (run : Nat) (owners : List (Option Nat × Option (Option Nat)))
  | cond (then_ : List Piece) (else_ : Option (List Piece))
  | hole
  deriving Inhabited, Repr, BEq

/-- A run's reference lowering: its fields and their provenance. -/
abbrev Reference := List Text.ModuleField × List Piece

/-- The statement-level `(@if …)` nodes of an instruction sequence, in pre-order (a node,
then the nodes in its then-branch, then in its else-branch). -/
partial def ifAnnotations (is : List TInstr) : List (List TInstr × Option (List TInstr)) :=
  is.flatMap go
where
  go : TInstr → List (List TInstr × Option (List TInstr))
    | .ifAnnotation _ t e => (t, e) :: (t.flatMap go ++ (e.map (·.flatMap go)).getD [])
    | .block _ _ b | .loop _ _ b | .tryTable _ _ _ b => b.flatMap go
    | .if _ _ a b => a.flatMap go ++ b.flatMap go
    | .try _ _ b cs ca => b.flatMap go ++ cs.flatMap (·.2.flatMap go) ++ (ca.map (·.flatMap go)).getD []
    | .hinted _ i => go i
    | _ => []

/-- The sequence with every statement-level `(@if …)` branch emptied (the code outside
the branches). -/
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

/-- A statement branch rendered as Wax WAT, inside an otherwise empty function. -/
def renderBranch (is : List TInstr) : Except String String :=
  render (.func none ⟨none, none⟩ [] is [] none)

/-- The function field's body, or a shape error. -/
def body? (where_ : String) : Text.ModuleField → Except String (List TInstr)
  | .func _ _ _ b _ _ => pure b
  | _ => throw s!"{where_}: expected a function field"

/-- A reference lookup: each run's fields and pieces at the current position. -/
abbrev Refs := Nat → Except String Reference

/-- The references one level down, inside the then-branch (`side = true`) or the
else-branch of the conditional at index `i`. -/
def descend (refs : Refs) (i : Nat) (side : Bool) : Refs := fun r => do
  let (fs, ps) ← refs r
  match fs[i]?, ps[i]? with
  | some (.moduleIf _ t e), some (.cond tp ep) =>
    if side then pure (t, tp) else
      match e, ep with
      | some e, some ep => pure (e, ep)
      | _, _ => throw s!"run {r}'s reference has no else-branch at field {i}"
  | some (.moduleIf ..), some _ => throw s!"run {r}'s reference has a hole for the conditional at field {i}"
  | _, _ => throw s!"run {r}'s reference has no conditional at field {i}"

/-- Check the fields `fs` with provenance `ps` against the references, the conditionals'
own nodes against the run owning this scope (`scope`). `where_` names the position. -/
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
    match p with
    | .hole => throw s!"{at_}: a hole in the combined output"
    | .leaf r =>
      let (rf, rp) ← refField r
      unless rp == .leaf r do throw s!"{at_}: run {r}'s reference did not lower this piece itself"
      unless (← render f) == (← render rf) do throw s!"{at_}: differs from run {r}'s reference"
    | .cond tp ep =>
      let .moduleIf c t e := f | throw s!"{at_}: provenance says a conditional, the field is not one"
      -- The conditional's own node belongs to the scope's run.
      let (rf, rp) ← refField scope
      let .moduleIf rc _ re := rf | throw s!"{at_}: run {scope}'s reference has no conditional here"
      unless rp matches .cond .. do throw s!"{at_}: run {scope}'s reference has no conditional piece here"
      unless (← render (.moduleIf c [] (e.map fun _ => []))) == (← render (.moduleIf rc [] (re.map fun _ => []))) do
        throw s!"{at_}: the condition differs from run {scope}'s reference"
      checkFields (descend refs i true) scope s!"{at_} then" t tp
      match e, ep with
      | some e, some ep => checkFields (descend refs i false) scope s!"{at_} else" e ep
      | none, none => pure ()
      | _, _ => throw s!"{at_}: provenance and field disagree on the else-branch"
    | .func r owners =>
      let b ← body? at_ f
      let (rf, rp) ← refField r
      let .func rr _ := rp | throw s!"{at_}: run {r}'s reference did not lower this function itself"
      unless rr == r do throw s!"{at_}: run {r}'s reference attributes the function to run {rr}"
      let rb ← body? at_ rf
      let mask (g : Text.ModuleField) (bb : List TInstr) : Text.ModuleField := match g with
        | .func id ty ls _ ex pr => .func id ty ls (maskBranches bb) ex pr
        | g => g
      unless (← render (mask f b)) == (← render (mask rf rb)) do
        throw s!"{at_}: the code outside the statement branches differs from run {r}'s reference"
      let nodes := ifAnnotations b
      unless nodes.length == owners.length do
        throw s!"{at_}: {nodes.length} statement conditionals but {owners.length} owner entries"
      for (((tb, eb), (tOwn, eo)), j) in (nodes.zip owners).zipIdx do
        let side (content : List TInstr) (o : Option Nat) (isThen : Bool) : Except String Unit := do
          let some o := o | throw s!"{at_} conditional {j}: a hole in the combined output"
          let (of, op) ← refField o
          let .func _ oowners := op | throw s!"{at_} conditional {j}: run {o}'s reference has no function piece"
          let ob ← body? at_ of
          let onodes := ifAnnotations ob
          match onodes[j]?, oowners[j]? with
          | some (ot, oe), some (oto, oeo) =>
            let (ocontent, oown) ← if isThen then pure (ot, oto) else match oe, oeo with
              | some oe, some oeo => pure (oe, oeo)
              | _, _ => throw s!"{at_} conditional {j}: run {o}'s reference has no else-branch"
            unless oown == some o do
              throw s!"{at_} conditional {j}: run {o}'s reference did not lower this branch itself"
            unless (← renderBranch content) == (← renderBranch ocontent) do
              throw s!"{at_} conditional {j}: differs from run {o}'s reference"
          | _, _ => throw s!"{at_} conditional {j}: run {o}'s reference has no such conditional"
        side tb tOwn true
        match eb, eo with
        | some eb, some eo => side eb eo false
        | none, none => pure ()
        | _, _ => throw s!"{at_} conditional {j}: provenance and body disagree on the else-branch"

/-- **Owner-run parity**: the combined fields `fs` (provenance `ps`) against the references
(`refs r`: run `r`'s fields and provenance), the top level owned by run `0`. -/
def checkOwnerParity (refs : Nat → Option Reference) (fs : List Text.ModuleField) (ps : List Piece) :
    Except String Unit :=
  checkFields (fun r => match refs r with
    | some x => pure x
    | none => throw s!"no reference lowering for run {r}") 0 "top level" fs ps

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance
