module

public import Batteries.Data.Except
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Defs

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

def perform (i : Input) (rows : List Row) (chosen : List Entry) : Result :=
  let names := chosen.map fun e => e.row.name
  match i.cmd.op with
  | .list => .ok (.listed (chosen.map Entry.row))
  | .remove =>
    if i.cmd.dryrun then .ok (.preview names)
    else .ok (.removed (chosen.map Entry.row) (rows.filter fun r => !picks i.cmd r))
  | .extract =>
    if !(chosen.all (safeLink chosen)) then .error .unsafeLink
    else if i.cmd.dryrun then .ok (.preview names)
    else if !(chosen.all (freshRoot i)) then .error .occupied
    else .ok (.extracted names (i.fs ++ chosen.map Entry.pathNode))
  | _ => .error .unsupported

def eval (l : Limits) (i : Input) : Result :=
  if i.cmd.op.adds then .error .unsupported
  else if ¬Within l i then .error .limit
  else
    let rows := i.archive.mergeSort byName
    match readRows rows with
    | none => .error .invalidMember
    | some es =>
      if ¬i.archive.Pairwise (fun r s => coexist r s = true) then .error .conflict
      else if !(selectorsValid i) then .error .badSelector
      else perform i rows (es.filter fun e => picks i.cmd e.row)

/-- Check an entire proposed result, including the new state or exact error. -/
def check (l : Limits) (i : Input) (out : Result) : Bool :=
  decide (eval l i = out)

end Silmaril.Formats.Sqlite.Sqlar.Logical
