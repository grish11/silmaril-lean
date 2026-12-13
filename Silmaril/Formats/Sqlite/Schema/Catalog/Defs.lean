module

public import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs

/-! An ordered, decoded observation of the main database's sqlite_schema.
The two coverage choices use the same relation on the tree at root 1. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Integrity

/-- The signed catalog rowid and the five decoded fields in storage order.
Retain NULL, spelling, SQL text and root numbers even for unfamiliar objects. -/
abbrev Stored := List (Int64 × List Value)

/-- Syntactic shape only. Which objects require a root or SQL is a binding obligation. -/
def fieldsOK (count : Nat) : List Value → Bool
  | [.text _, .text _, .text _, root, sql] =>
    let inRange := match root with
      | .null => true
      | .integer n => n.toInt == 0 || (2 ≤ n.toInt && n.toInt ≤ count)
      | _ => false
    inRange && (sql matches .null | .text _)
  | _ => false

/-- A cell contributes exactly one complete row. -/
def Stores (count : Nat) (cell : Cell) (row : Int64 × List Value) : Prop :=
  cell.rowid = some row.1 ∧ cell.Decoded ∧ row.2 = cell.record ∧ fieldsOK count row.2

def row? (count : Nat) (cell : Cell) : Option (Int64 × List Value) :=
  if cell.Decoded ∧ fieldsOK count cell.record then
    cell.rowid.map fun id => (id, cell.record)
  else none

/-- The narrower profile requires the schema tree itself to be a single leaf.
The file may contain many other pages. -/
def RepresentsAt (singlePage : Bool) (rows : Stored) (file : Bytes) (header : Header) : Prop :=
  header.encoding = 1 ∧ 1 ≤ header.schemaFormat ∧ header.schemaFormat ≤ 4 ∧
  ∃ tree, Tree.TableTree file header 1 tree ∧
    (singlePage = true → ∃ leaf, tree = .leaf 1 leaf) ∧
    List.Forall₂ (Stores header.pageCount) tree.rows rows

def Represents (singlePage : Bool) (rows : Stored) (file : Bytes) : Prop :=
  ∃ header, RepresentsAt singlePage rows file header

/-- Preflight with one level of fuel so the narrow reader never visits children.
The walker checks header provenance, tree shape, page layout and order. -/
def readAt? (singlePage : Bool) (file : Bytes) (header : Header) : Option Stored := do
  guard (header.encoding = 1 ∧ 1 ≤ header.schemaFormat ∧ header.schemaFormat ≤ 4)
  guard (singlePage = true → Tree.leftHeight? file header 1 1 = some 0)
  let tree ← Tree.walk? file header 1
  (Integrated.rowsOf tree).mapM (row? header.pageCount)

def read? (singlePage : Bool) (file : Bytes) : Option Stored :=
  (decodeHeader? file).bind (readAt? singlePage file)

/-- Compatibility with text-only consumers. A NULL SQL or root stops the
whole projection. No empty-string sentinel and no skipped objects. -/
def Stored.textRows? (rows : Stored) : Option (List SchemaRow) :=
  rows.mapM fun row => SchemaRow.ofRecord? row.2

end Silmaril.Formats.Sqlite.Schema.Catalog
