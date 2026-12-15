module

public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Report

/-! Read-only raw observations for the two replay profiles. These declarations
neither use nor extend the mainline VACUUM writer or its accepted inputs. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.ReplayImage

open BTree.Wire.Tree (Assembly Limits)
open Integrity hiding SchemaRow Object

structure SchemaRow where
  rowid : Int64
  type : String
  name : String
  tableName : String
  rootPage : Nat
  sql : Option String
  payload : Bytes
  deriving DecidableEq

abbrev Rows := List (Int64 × Bytes)

/-- Rows retain all on-disk slots, including short records after ALTER and
text that cannot be decoded losslessly as a Lean String. -/
inductive Contents where
  | table (rows : Rows)
  | index (records : List Bytes)
  deriving DecidableEq

structure Object where
  schema : SchemaRow
  contents? : Option Contents

structure Supported where
  image : File.Image
  objects : List Object

structure CatalogEntry where
  rowid : Int64
  kind : String
  name : String
  tableName : String
  sql : Option String
  contents? : Option Contents
  deriving DecidableEq

structure Observation where
  encoding : File.TextEncoding
  userVersion : Nat
  applicationId : Nat
  cacheSize : Int
  objects : List CatalogEntry
  deriving DecidableEq

/-- Pair contents with the catalog row that selected them. Physical root
addresses may change. A missing tree is distinct from an empty tree. -/
def Supported.observation (db : Supported) : Observation :=
  let h := db.image.header
  { encoding := h.encoding, userVersion := h.userVersion
    applicationId := h.applicationId, cacheSize := h.cacheSize
    objects := db.objects.map fun obj =>
      let row := obj.schema
      ⟨row.rowid, row.type, row.name, row.tableName, row.sql, obj.contents?⟩ }

def schemaRow? (encoding : File.TextEncoding) (cell : Int64 × Bytes) : Option SchemaRow := do
  let values ← Record.decode? encoding cell.2
  let [.text kind, .text name, .text tableName, .integer root, ddl] := values.toList | none
  guard (root.toInt ≥ 0)
  let sql ← match ddl with
    | .text s => some (some s)
    | .null => some none
    | _ => none
  pure ⟨cell.1, kind, name, tableName, root.toInt.toNat, sql, cell.2⟩

inductive Failure where
  | stopped (why : WholeImage.Stop)
  | issues (view : Report.View)
  | binding
  deriving Repr

/-- Project the in-order sequence without treating table separators as
records or dropping index records stored on interior pages. -/
def contents (a : Assembly) : Contents :=
  match a.family with
  | .table => .table (a.entries.filterMap fun
      | .tableRow key raw => some (key, .ofList raw)
      | _ => none)
  | .index => .index (a.entries.filterMap fun
      | .indexRecord raw => some (.ofList raw)
      | _ => none)

/-- The root is compared within each file. Source and output may give
the same declaration different physical roots. -/
def bound (schema : Report.Schema) (row : SchemaRow) (cell : Integrity.Cell)
    (a : Assembly) : Bool :=
  match Integrity.objectOf? schema.interp cell with
  | none => false
  | some obj =>
      cell.rowid == some row.rowid && row.type == obj.row.type &&
      row.name == obj.row.name && row.tableName == obj.row.tableName &&
      row.sql == some obj.row.sql && row.rootPage == obj.row.rootPage &&
      row.rootPage == a.root && a.family == obj.definition.kind

def project {file : Bytes} {limits : Limits} (schema : Report.Schema)
    (s : WholeImage.Snapshot file limits) : Except Failure Supported := do
  let image := s.free.image
  let .table rows := contents s.forest.schema.assembly | throw .binding
  unless rows.length == s.forest.objects.length do throw .binding
  let objects ← (rows.zip s.forest.objects).mapM fun (raw, cell, t) => do
    let some row := schemaRow? image.header.encoding raw | throw .binding
    let a := t.assembly
    unless bound schema row cell a do throw .binding
    pure (Object.mk row (some (contents a)))
  pure ⟨image, objects⟩

inductive Mode where
  | off | full | incremental
  deriving DecidableEq, Repr

def modeOf (h : File.Header) : Mode :=
  if !h.autoVacuum then .off else if h.incrementalVacuum then .incremental else .full

/-- The fixed, zero-reserve replay profiles use the current page size. -/
def Geometry (h : File.Header) : Prop := File.validPageSize h.pageSize = true ∧ h.reserved = 0

instance (h : File.Header) : Decidable (Geometry h) := by unfold Geometry; infer_instance

def Headers (a b : File.Header) : Prop :=
  b.pageSize = a.pageSize ∧ b.reserved = a.reserved ∧
  b.schemaCookie = (a.schemaCookie + 1) % 2^32 ∧
  b.changeCounter = (a.changeCounter + 1) % 2^32 ∧
  b.versionValidFor = b.changeCounter ∧ b.freelistCount = 0

instance (a b : File.Header) : Decidable (Headers a b) := by
  unfold Headers
  infer_instance

def Transition (before after : Supported) : Prop :=
  after.observation = before.observation ∧ Headers before.image.header after.image.header

instance (before after : Supported) : Decidable (Transition before after) := by
  unfold Transition
  infer_instance

end Silmaril.Formats.Sqlite.Vacuum.ReplayImage
