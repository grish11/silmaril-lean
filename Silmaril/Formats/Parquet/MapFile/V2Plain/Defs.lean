module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Defs
public import Silmaril.Formats.Parquet.MapPage.V2Plain.Defs

/-! Opt-in ordered codec-0 V2 PLAIN MAP. The two independently paged
leaves share a row sequence, not necessarily any page boundary. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain

open Silmaril.Relational
export ListFile.V2Plain (Root Limits Fits Profile slotCount)
export MapPage.V2Plain (Entry Row lookup)

structure Names where
  root : String
  outer : String
  explicitRoot : Bool

def Names.top (n : Names) : Footer.SchemaElement :=
  ⟨none, none, if n.explicitRoot then some .required else none, n.root, some 1⟩
def Names.parent (n : Names) : Footer.SchemaElement := ⟨none, none, some .optional, n.outer, some 1⟩
def wrapper : Footer.SchemaElement := ⟨none, none, some .repeated, "key_value", some 2⟩
def keyNode : Footer.SchemaElement := ⟨some .int32, none, some .required, "key", none⟩
def valueNode : Footer.SchemaElement := ⟨some .int32, none, some .optional, "value", none⟩
def Names.schema (n : Names) := [n.top, n.parent, wrapper, keyNode, valueNode]

inductive Fault where
  | columns
  | profile
  | span
  | pair (cause : MapPage.V2Plain.Error)
  | rows
  | slots
  deriving DecidableEq, Repr

inductive Failure where
  | fileLimit
  | snapshot (cause : Snapshot.Error Unit)
  | schemaItems (cause : Footer.NestedLeaf.Error)
  | shape
  | annotation
  | budget
  | group (index : Nat) (cause : Fault)
  deriving DecidableEq, Repr

/-- The only logical member must be MAP with an empty payload. -/
def checkMap (r : ThriftCompact.Traversal.Reader) (outer : Footer.ColumnOrder.Item) : Except Failure Unit := do
  let [logical] := outer.fields.filter (·.id == 10) | throw .annotation
  if logical.type ≠ .payload .struct then throw .annotation
  let (members, stop) ← (ThriftCompact.Traversal.readStruct r logical.start).mapError fun _ => .annotation
  let [member] := members | throw .annotation
  if stop ≠ logical.stop ∨ member.id ≠ 2 ∨ member.type ≠ .payload .struct then throw .annotation
  let (payload, end_) ← (ThriftCompact.Traversal.readStruct r member.start).mapError fun _ => .annotation
  if payload ≠ [] ∨ end_ ≠ member.stop then throw .annotation
  match outer.fields.filter (·.id == 6) with
  | [] => return ()
  | [legacy] =>
    if legacy.type ≠ .payload .i32 then throw .annotation
    let (tag, next) ← (ThriftCompact.readSigned .i32 r.mode r.source legacy.start).mapError fun _ => .annotation
    if tag ≠ 1 ∨ next ≠ legacy.stop then throw .annotation
  | _ => throw .annotation

local instance schemaEq : DecidableEq Footer.SchemaElement := by
  intro a b
  cases a; cases b; simp only [Footer.SchemaElement.mk.injEq]; infer_instance

/-- Snapshot validation checks the column paths and physical types in order. -/
def namesOf (schema : List Footer.SchemaElement) : Option Names := do
  let [root, outer, _, _, _] := schema | none
  let n : Names := ⟨root.name, outer.name, root.repetition.isSome⟩
  if schema = n.schema then some n else none

def openFile (l : ListFile.Limits) (src : Bytes) : Except Failure (Snapshot.Checked × Names) := do
  if l.maxFileBytes < src.length then throw .fileLimit
  let snap ← (Snapshot.check l.snapshot src).mapError .snapshot
  let some n := namesOf snap.metadata.schema | throw .shape
  let (_, items) ← (Footer.NestedLeaf.readItems l.snapshot.footer snap).mapError .schemaItems
  let [a, b, c, d, e] := items | throw .shape
  if !(ListFile.unannotated a && ListFile.unannotated c && ListFile.unannotated d && ListFile.unannotated e)
    then throw .annotation
  checkMap (Footer.ColumnOrder.footerReader l.snapshot.footer snap) b
  return (snap, n)

def leaf (l : ListFile.Limits) (s : Footer.Span) : MapPage.V2Plain.Leaf := ⟨s, l.framing, l.page⟩

/-- Each sibling has one slot for a null or empty map and one per actual entry otherwise. -/
def leafSlots (rs : List Row) := (rs.map (fun row => max 1 (row.getD []).length)).sum

/-- Use with a validated snapshot. Path and type checks belong to opening.
Key pages finish before value pages, then alignment precedes count checks. -/
def readGroup (l : ListFile.Limits) (src : Bytes) (footer : Nat) (g : Footer.RowGroup) :
    Except Fault (List Row) := do
  let [k, v] := g.columns | throw .columns
  if ¬ (Profile k ∧ Profile v) then throw .profile
  let some ks := Page.columnSpan footer k.metadata | throw .span
  let some vs := Page.columnSpan footer v.metadata | throw .span
  let rs ← (MapPage.V2Plain.readPair src (leaf l ks) (leaf l vs)).mapError .pair
  if (rs.length : Int) ≠ g.numRows then throw .rows
  let slots := leafSlots rs
  if (slots : Int) ≠ k.metadata.numValues ∨ (slots : Int) ≠ v.metadata.numValues then throw .slots
  return rs

inductive Kind where
  | nullableMapInt32
  deriving DecidableEq, Repr

/-- Physical entries retain duplicates and order. Use lookup for the logical last value. -/
abbrev Cell (_ : Kind) := List Entry
def signature (name : String) : Scan.Schema String Kind := ⟨1, fun _ => (name, .nullableMapInt32)⟩

def table (name : String) (rs : List Row) : Reader.RowGroup (signature name) Cell :=
  rs.map fun row _ => row

def source (l : Limits) (src : Bytes) (footer : Nat) (name : String) (gs : List Footer.RowGroup) :
    Reader.Source (Footer.RowGroup × Nat) (signature name) Cell Failure :=
  ⟨gs.zipIdx, fun (g, j) => ((readGroup l.file src footer g).mapError (.group j)).map (table name),
    fun _ => .ok ()⟩

def openSource (r : Root) (l : Limits) (src : Bytes) :
    Except Failure (Σ s : Scan.Schema String Kind, Reader.Source (Footer.RowGroup × Nat) s Cell Failure) := do
  let (snap, n) ← openFile l.file src
  if r = .strict ∧ n.explicitRoot then throw .shape
  let gs := snap.metadata.rowGroups
  if ¬ Fits l gs then throw .budget
  return ⟨signature n.outer, source l src snap.footer.start n.outer gs⟩

def readAll (r : Root) (l : Limits) (src : Bytes) : Arrow.Events.EventStream String Cell Failure :=
  Reader.readAll (openSource r l src)

end Silmaril.Formats.Parquet.MapFile.V2Plain
