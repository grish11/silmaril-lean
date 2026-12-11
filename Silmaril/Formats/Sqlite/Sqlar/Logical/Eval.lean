module

public import Batteries.Data.Except
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Observer

/-! Pure reference implementation. Inflation is post-checked for exact size.
Only use trusted inputs or independently bound the decoder's resource use. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

def decode (sz : Int) : Data → Option Content
  | .null => some .directory
  | .text t => some (.link t)
  | .blob b =>
    if sz = b.size then some (.file b)
    else if b.size < sz.toNat then
      match Compression.zlibDecompress b with
      | none => none
      | some raw => if sz = raw.size then some (.file raw) else none
    else none

def readRows : List Row → Option (List Entry)
  | [] => some []
  | r :: rs => do
    guard (shape r)
    let c ← decode r.sz r.data
    let es ← readRows rs
    return ⟨r, c⟩ :: es

variable {α : Type} [Observer α]

def perform (q : Request) (o : α) (rows : List Row) (chosen : List Entry) : Result :=
  let names := chosen.map fun e => e.row.name
  match q.op with
  | .list => .ok (.listed (chosen.map Entry.row))
  | .remove =>
    if q.dryrun then .ok (.preview names)
    else .ok (.removed (chosen.map Entry.row) (rows.filter fun r => !picks q r))
  | .extract =>
    if !(chosen.all (safeLink chosen)) then .error .unsafeLink
    else if q.dryrun then .ok (.preview names)
    else if chosen.any (occupiedRoot o) then .error .occupied
    else if !(chosen.all fun e => Observer.vacant o (top e.row.name)) then
      .error .insufficientObservations
    else .ok (.extracted names (chosen.map Entry.pathNode))
  | _ => .error .unsupported

def evalWith (l : Limits) (q : Request) (o : α) : Result :=
  if q.op.adds then .error .unsupported
  else match Observer.completeArchive? o with
  | none => .error .insufficientObservations
  | some xs =>
    if ¬WithinRows l q xs then .error .limit
    else
      let rows := xs.mergeSort byName
      match readRows rows with
      | none => .error .invalidMember
      | some es =>
        if ¬xs.Pairwise (fun r s => coexist r s = true) then .error .conflict
        else if !(selectorsValid q xs) then .error .badSelector
        else perform q o rows (es.filter fun e => picks q e.row)

def checkWith (l : Limits) (q : Request) (o : α) (out : Result) : Bool :=
  decide (evalWith l q o = out)

/-- Concrete entry points retain the original command, observation and result types. -/
def eval (l : Limits) (q : Request) (o : Observations) : Result := evalWith l q o

def check (l : Limits) (q : Request) (o : Observations) (out : Result) : Bool :=
  checkWith l q o out

end Silmaril.Formats.Sqlite.Sqlar.Logical
