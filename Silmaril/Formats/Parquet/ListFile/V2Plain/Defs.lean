module

public import Silmaril.Formats.Parquet.ListFile.Defs
public import Silmaril.Formats.Parquet.ListPage.V2Plain.Defs

/-! Opt-in ordered traversal of one nullable LIST of nullable INT32.
Every codec-0 V2 PLAIN page starts at a complete row boundary. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain

open Silmaril.Relational

inductive Root where
  | strict
  | compatible
  deriving Repr, DecidableEq

structure Limits where
  file : ListFile.Limits := {}
  maxGroups : Nat := 65536
  maxRows : Nat := 1048576
  maxSlots : Nat := 1048576

def slotCount (g : Footer.RowGroup) := (g.columns.map (·.metadata.numValues.toNat)).sum

/-- Footer totals are preflighted. Page counts are reconciled per group. -/
def Fits (l : Limits) (gs : List Footer.RowGroup) : Prop :=
  gs.length ≤ l.maxGroups ∧ (gs.map (·.numRows.toNat)).sum ≤ l.maxRows ∧
    (gs.map slotCount).sum ≤ l.maxSlots

instance (l : Limits) (gs : List Footer.RowGroup) : Decidable (Fits l gs) := by
  unfold Fits
  infer_instance

/-- Narrow encoding profile. Neither dictionary nor auxiliary sections are read. -/
def Profile (c : Footer.ColumnChunk) : Prop :=
  c.metadata.codec = 0 ∧ 0 ∈ c.metadata.encodings ∧ 3 ∈ c.metadata.encodings ∧
    (∀ t ∈ c.metadata.encodings, t = 0 ∨ t = 3) ∧
    c.metadata.dictionaryPageOffset = none ∧ c.metadata.indexPageOffset = none ∧
    c.offsetIndexOffset = none ∧ c.offsetIndexLength = none ∧
    c.columnIndexOffset = none ∧ c.columnIndexLength = none ∧
    c.metadata.bloomFilterOffset = none ∧ c.metadata.bloomFilterLength = none

instance (c : Footer.ColumnChunk) : Decidable (Profile c) := by
  unfold Profile
  infer_instance

abbrev Pages := List ListPage.V2Plain.Result
def groupRows (ps : Pages) := ps.flatMap (·.rows)
def groupSlots (ps : Pages) := ps.flatMap (·.events)

inductive Fault where
  | column
  | profile
  | span
  | pageLimit
  | page (ordinal cursor : Nat) (cause : ListPage.V2Plain.Failure)
  | rows
  | slots
  deriving DecidableEq, Repr

/-- Fuel bounds the number of frames within this original chunk. -/
def pages (l : ListFile.Limits) (src : Bytes) (span : Footer.Span) (k pos : Nat) :
    Nat → Except Fault Pages
  | 0 => if pos = span.stop then .ok [] else .error .pageLimit
  | fuel + 1 => do
    if pos = span.stop then return []
    let page ← (ListPage.V2Plain.read l.framing l.page 0 src span pos).mapError (.page k pos)
    let more ← pages l src span (k + 1) page.frame.payload.stop fuel
    return page :: more

def readGroup (l : ListFile.Limits) (src : Bytes) (footer : Nat) (g : Footer.RowGroup) :
    Except Fault Pages := do
  let [c] := g.columns | throw .column
  if ¬ Profile c then throw .profile
  let some span := Page.columnSpan footer c.metadata | throw .span
  let ps ← pages l src span 0 span.start l.framing.maxPages
  if ((groupRows ps).length : Int) ≠ g.numRows then throw .rows
  if ((groupSlots ps).length : Int) ≠ c.metadata.numValues then throw .slots
  return ps

inductive Failure where
  | opening (cause : ListFile.OpenError)
  | shape
  | budget
  | group (index : Nat) (cause : Fault)
  deriving DecidableEq, Repr

def signature (name : String) : Scan.Schema String Kind :=
  ⟨1, fun _ => (name, .nullableListOfNullableInt32)⟩

def table (name : String) (ps : Pages) : Reader.RowGroup (signature name) Cell :=
  (groupRows ps).map fun row _ => row

def source (l : Limits) (src : Bytes) (footer : Nat) (name : String) (gs : List Footer.RowGroup) :
    Reader.Source (Footer.RowGroup × Nat) (signature name) Cell Failure :=
  ⟨gs.zipIdx, fun (g, j) => ((readGroup l.file src footer g).mapError (.group j)).map (table name),
    fun _ => .ok ()⟩

/-- The shared opener validates the path and physical type at every original
ordinal. Strict mode additionally requires omission of root repetition. -/
def openSource (r : Root) (l : Limits) (src : Bytes) :
    Except Failure (Σ s : Scan.Schema String Kind, Reader.Source (Footer.RowGroup × Nat) s Cell Failure) := do
  let checked ← (ListFile.openFile l.file src).mapError .opening
  if r = .strict ∧ checked.shape.root.repetition.isSome then throw .shape
  if checked.shape.element.numChildren.isSome then throw .shape
  let gs := checked.snapshot.metadata.rowGroups
  if ¬ Fits l gs then throw .budget
  let name := checked.shape.outer.name
  return ⟨signature name, source l src checked.snapshot.footer.start name gs⟩

def readAll (r : Root) (l : Limits) (src : Bytes) : Arrow.Events.EventStream String Cell Failure :=
  Reader.readAll (openSource r l src)

end Silmaril.Formats.Parquet.ListFile.V2Plain
