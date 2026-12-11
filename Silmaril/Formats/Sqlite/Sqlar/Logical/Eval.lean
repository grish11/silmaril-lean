module

public import Batteries.Data.Except
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Observer
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Backend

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

/-- Check logical limits before invoking any payload implementation. -/
def preflight (l : Limits) (q : Request) (o : α) : Except Error (List Row) :=
  if q.op.adds then .error .unsupported
  else match Observer.completeArchive? o with
  | none => .error .insufficientObservations
  | some xs => if ¬WithinRows l q xs then .error .limit else .ok xs

def finish (q : Request) (o : α) (xs rows : List Row) (entries : Option (List Entry)) : Result :=
  match entries with
  | none => .error .invalidMember
  | some es =>
    if ¬xs.Pairwise (fun r s => coexist r s = true) then .error .conflict
    else if !(selectorsValid q xs) then .error .badSelector
    else perform q o rows (es.filter fun e => picks q e.row)

def evalWith (l : Limits) (q : Request) (o : α) : Result :=
  match preflight l q o with
  | .error err => .error err
  | .ok xs =>
    let rows := xs.mergeSort byName
    finish q o xs rows (readRows rows)

def checkWith (l : Limits) (q : Request) (o : α) (out : Result) : Bool :=
  decide (evalWith l q o = out)

/-- Concrete entry points retain the original command, observation and result types. -/
def eval (l : Limits) (q : Request) (o : Observations) : Result := evalWith l q o

def check (l : Limits) (q : Request) (o : Observations) (out : Result) : Bool :=
  checkWith l q o out

variable {β : Type} [Backend β]

def decodeUsing (b : β) (r : Row) : Except Refusal (Option Content) :=
  match packed? r with
  | none => .ok (decode r.sz r.data)
  | some p => (Backend.inflate b p).map (Option.map Content.file)

def readUsing (b : β) : List Row → Except Refusal (Option (List Entry))
  | [] => .ok (some [])
  | r :: rs => do
    if !shape r then return none
    let some c ← decodeUsing b r | return none
    let some es ← readUsing b rs | return none
    return some (⟨r, c⟩ :: es)

/-- Outer errors mean no decision. Inner errors are logical command outcomes. -/
def evalUsing (b : β) (l : Limits) (q : Request) (o : α) : Except Refusal Result :=
  match preflight l q o with
  | .error err => .ok (.error err)
  | .ok xs =>
    let rows := xs.mergeSort byName
    (readUsing b rows).map (finish q o xs rows)

end Silmaril.Formats.Sqlite.Sqlar.Logical
