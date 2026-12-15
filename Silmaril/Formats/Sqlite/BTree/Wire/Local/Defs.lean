module

public import Silmaril.Formats.Sqlite.BTree.Wire.Defs
public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # Geometry-indexed SQLite b-tree pages

`Wire.PageView` is the unrefined representation. `Framed` binds its fields
to the original page. `Page` retains that view and the ordered freeblocks
under the local profile in `Layout`. No ownership or tree traversal is assumed.
See [SQLite file format §1.6](https://www.sqlite.org/fileformat.html#b_tree_pages). -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire.Local

open Integrity.Ownership (Frame)

/-- Independent field equations for the unchecked wire reader. Cell/varint
decoding and the logical decoder remain shared primitives. -/
structure Framed (bytes : File.View) (u n : Nat) (v : PageView) : Prop where
  fits : u ≤ bytes.length
  source : v.page = bytes
  usable : v.usableSize = u
  number : v.number = n
  tag : ((Integrity.usablePrefix bytes u).get? (Integrity.headerOffset n)).bind
    (fun b => PageKind.ofTypeByte? b.toNat) = some v.header.kind
  first : (Integrity.usablePrefix bytes u).be? (Integrity.headerOffset n + 1) 2 = some v.header.firstFreeblock
  count : (Integrity.usablePrefix bytes u).be? (Integrity.headerOffset n + 3) 2 = some v.header.cellCount
  content : (Integrity.usablePrefix bytes u).be? (Integrity.headerOffset n + 5) 2 = some v.header.contentStartField
  fragments : (Integrity.usablePrefix bytes u).be? (Integrity.headerOffset n + 7) 1 = some v.header.fragmented
  right : (if v.header.kind.isInterior then
    some <$> (Integrity.usablePrefix bytes u).be? (Integrity.headerOffset n + 8) 4
    else some none) = some v.header.rightChild?
  array : v.pointerArraySpan = v.header.pointerArraySpan n
  pointers : (List.range v.header.cellCount).mapM (fun i =>
    (Integrity.usablePrefix bytes u).be? (v.header.pointerArrayStart n + 2 * i) 2) = some v.pointers
  cells : v.pointers.mapM (readCellView? (Integrity.usablePrefix bytes u) u v.header.kind) = some v.cells
  tail : bytes.sub? u (bytes.length - u) = some v.reservedTail
  logical : (match v.header.kind with
    | .tableLeaf => LogicalPage.leaf <$> Integrity.decodeLeaf? bytes u n .table
    | .indexLeaf => LogicalPage.leaf <$> Integrity.decodeLeaf? bytes u n .index
    | .tableInterior => LogicalPage.interior <$> Integrity.Interior.read? bytes u n
    | .indexInterior => LogicalPage.interior <$> Integrity.Interior.read? bytes u n) = some v.logical

/-- The header reserve field is one byte. Only its size, the page size,
auto-vacuum flag and effective page count affect local address checks. -/
abbrev Available (f : Frame) (n : Nat) : Prop :=
  f.Admitted ∧ f.header.reserved < 256 ∧ f.InBounds n ∧ ¬ f.Reserved n

/-- An outgoing child or spill pointer cannot designate the schema root,
a reserved address or the page itself. No target bytes are consulted. -/
def linkOk (f : Frame) (n : Nat) : Option Nat → Bool
  | none => true
  | some i => decide (1 < i ∧ i ≠ n ∧ f.InBounds i ∧ ¬ f.Reserved i)

/-- Position-preserving conversion for the shared space checker. -/
def cellSpans (v : PageView) : Array File.Freeblocks.Span :=
  v.cells.toArray.map fun c => ⟨c.span.start, c.span.stop⟩

def blocks? (v : PageView) : Option (List File.Freeblocks.Span) :=
  let usable := Integrity.usablePrefix v.page v.usableSize
  File.Freeblocks.read? usable v.header.contentStart (usable.length / 4) v.header.firstFreeblock

/-- Space uses the shared aggregate fragment profile. Empty leaves need a
root check by the caller. The only permitted empty interior is page one. -/
def Layout (f : Frame) (n : Nat) (v : PageView) : Prop :=
  Available f n ∧ v.page.length = f.header.pageSize ∧
  (n = 1 → v.kind.treeKind = .table) ∧
  (v.kind.isInterior = true → v.header.cellCount = 0 → n = 1) ∧
  v.pointerArraySpan.stop ≤ v.header.contentStart ∧ v.header.contentStart ≤ v.usableSize ∧
  v.cells.map (·.offset) = v.pointers ∧
  linkOk f n v.header.rightChild? = true ∧
  v.cells.all (fun c => linkOk f n c.leftChild? &&
    linkOk f n (c.payload?.bind (·.firstOverflow?))) = true ∧
  Rowid.checkSpace (Integrity.usablePrefix v.page v.usableSize) v.header.contentStart
    v.header.firstFreeblock v.header.fragmented (cellSpans v) = true

instance (f : Frame) (n : Nat) (v : PageView) : Decidable (Layout f n v) := by
  unfold Layout; infer_instance

/-- Reading here is page-local. The supplied frame need not have been parsed
from this source. Image readers additionally bind the address to the file. -/
structure Reads (f : Frame) (n : Nat) (bytes : File.View) (v : PageView) : Prop where
  framed : Framed bytes f.header.usableSize n v
  coherent : v.coherentOk = true
  layout : Layout f n v
  blocks : ∃ bs, blocks? v = some bs

/-- A certified refinement of the same page consumed by wire tree assembly.
The origin witness is erased. `Page.reads` recovers all field equations. -/
structure Page (f : Frame) (n : Nat) where
  view : PageView
  freeblocks : List File.Freeblocks.Span
  origin : ∃ bytes, readPage? bytes f.header.usableSize n = some view
  layout : Layout f n view
  scanned : blocks? view = some freeblocks

/-- Package a page with its frame and address when these are not fixed. -/
abbrev Located := (f : Frame) × (n : Nat) × Page f n

/-- The four subtypes share the wire tag and all positional data. -/
abbrev OfKind (f : Frame) (n : Nat) (k : PageKind) := {p : Page f n // p.view.kind = k}

abbrev TableLeaf (f : Frame) (n : Nat) := OfKind f n .tableLeaf
abbrev IndexLeaf (f : Frame) (n : Nat) := OfKind f n .indexLeaf
abbrev TableInterior (f : Frame) (n : Nat) := OfKind f n .tableInterior
abbrev IndexInterior (f : Frame) (n : Nat) := OfKind f n .indexInterior

def Page.classify {f : Frame} {n : Nat} (p : Page f n) : (k : PageKind) × OfKind f n k :=
  ⟨p.view.kind, p, rfl⟩

/-- Refine the canonical wire result, retaining the freeblock scan. -/
def read? (f : Frame) (n : Nat) (bytes : File.View) : Option (Page f n) :=
  (readPage? bytes f.header.usableSize n).pbind fun v hv =>
    if h : Layout f n v then
      (blocks? v).pbind fun bs hb => some ⟨v, bs, ⟨bytes, hv⟩, h, hb⟩
    else none

def readImage? (image : File.Image) (n : Nat) : Option (Page (.ofImage image) n) :=
  (image.page? n).bind (read? (.ofImage image) n)

end Silmaril.Formats.Sqlite.BTree.Wire.Local
