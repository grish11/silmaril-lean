module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Defs

/-! Paired V2 PLAIN chunks for an optional MAP with required signed INT32
keys and optional signed INT32 values. The caller selects the two local
spans and admits codec 0. This module does not open a footer. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.MapPage.V2Plain

abbrev Entry := Int32 × Option Int32
abbrev Row := Option (List Entry)

def keys (row : Row) : ListPage.Row := row.map (List.map fun e => some e.1)
def values (row : Row) : ListPage.Row := row.map (List.map Prod.snd)

/-- Null parents have no shape. A present empty container has shape some zero. -/
def shape (row : ListPage.Row) : Option Nat := row.map List.length

/-- Retain physical entry order. The logical value is the last occurrence,
including a null value. Missing keys produce outer none. -/
def lookup (key : Int32) (xs : List Entry) : Option (Option Int32) :=
  xs.foldl (fun old e => if e.1 = key then some e.2 else old) none

def entries : List (Option Int32) → List (Option Int32) → Option (List Entry)
  | [], [] => some []
  | some k :: ks, v :: vs => (entries ks vs).map ((k, v) :: ·)
  | _, _ => none

def pairRow : ListPage.Row → ListPage.Row → Option Row
  | none, none => some none
  | some ks, some vs => (entries ks vs).map some
  | _, _ => none

/-- Neither the row sequence nor the inner entry sequence may be truncated. -/
def align : List ListPage.Row → List ListPage.Row → Option (List Row)
  | [], [] => some []
  | k :: ks, v :: vs => do
    let row ← pairRow k v
    return row :: (← align ks vs)
  | _, _ => none

inductive Side where
  | key
  | value
  deriving DecidableEq, Repr

/-- Only an actual entry has a key. Reuse the LIST event constructors
after checking the original level pair and the presence of the key. -/
def keySlot : Nat × Nat × Option Int32 → Except ListPage.Error ListPage.Event
  | (0, 0, none) => .ok .nullList
  | (0, 1, none) => .ok .emptyList
  | (0, 2, some x) => .ok (.first (some x))
  | (1, 2, some x) => .ok (.next (some x))
  | _ => .error .levelPair

def keySections (l : Hybrid.Limits) (count : Nat) (rep defn words : Bytes) :
    Except ListPage.Error (List ListPage.Event) := do
  let rs ← (Hybrid.decode 1 count l rep).mapError .repetition
  let ds ← (Hybrid.decode 2 count l defn).mapError .definition
  if ds.any (· > 2) then throw .levelPair
  let mask := ds.map (· == 2)
  let xs ← (Plain.decodeInt32 (mask.count true) words).mapError .plain
  let slots ← (FlatPage.reconstruct mask xs).mapError .reconstruct
  (rs.zip (ds.zip slots)).mapM keySlot

def decodeKeys (l : ListPage.Limits) (i : Page.DataV2) (body : Bytes) :
    Except ListPage.V2Plain.Failure (List ListPage.Event × List ListPage.Row) := do
  if l.maxRows < i.numRows then throw (.page .rowLimit)
  if body.length < i.repetitionBytes + i.definitionBytes then throw (.page .bodySize)
  let rest := body.toList.drop i.repetitionBytes
  let es ← (keySections l.levels i.numValues (.ofList (body.toList.take i.repetitionBytes))
    (.ofList (rest.take i.definitionBytes)) (.ofList (rest.drop i.definitionBytes))).mapError .page
  return (es, ← ListPage.V2Plain.assemble i es)

structure Leaf where
  span : Footer.Span
  framing : Page.Limits := {}
  page : ListPage.Limits := {}

/-- The value leaf has the existing LIST slot grammar. Both leaves verify
the original stored body before interpreting either level section. -/
def readPage (side : Side) (src : Bytes) (l : Leaf) (pos : Nat) :
    Except ListPage.V2Plain.Failure ListPage.V2Plain.Result :=
  match side with
  | .value => ListPage.V2Plain.read l.framing l.page 0 src l.span pos
  | .key => do
    let f ← (Page.readPage l.framing src l.span pos).mapError .framing
    let .dataV2 i := f.value.kind | throw (.page .pageKind)
    if i.encoding ≠ 0 then throw (.page .encoding)
    if f.value.uncompressedSize ≠ f.value.compressedSize then throw (.page .bodySize)
    let status ← (Page.Checksum.verify l.page.maxBodyBytes src f).mapError .checksum
    let (es, rows) ← decodeKeys l.page i (Page.Checksum.payloadBytes src f)
    return ⟨f, status, es, rows⟩

inductive Error where
  | span (side : Side)
  | pageLimit (side : Side)
  | page (side : Side) (pos : Nat) (why : ListPage.V2Plain.Failure)
  | alignment
  deriving DecidableEq, Repr

abbrev Pages := List ListPage.V2Plain.Result

def pages (side : Side) (src : Bytes) (l : Leaf) (pos : Nat) : Nat → Except Error Pages
  | 0 => if pos = l.span.stop then .ok [] else .error (.pageLimit side)
  | fuel + 1 => do
    if pos = l.span.stop then return []
    let x ← (readPage side src l pos).mapError (.page side pos)
    return x :: (← pages side src l x.frame.payload.stop fuel)

def readChunk (side : Side) (src : Bytes) (l : Leaf) : Except Error Pages :=
  if l.span.start < l.span.stop ∧ l.span.stop ≤ src.length then
    pages side src l l.span.start l.framing.maxPages
  else .error (.span side)

def rows (ps : Pages) := ps.flatMap (·.rows)
def slots (ps : Pages) := ps.flatMap (·.events)

def readPair (src : Bytes) (key value : Leaf) : Except Error (List Row) := do
  let ks ← readChunk .key src key
  let vs ← readChunk .value src value
  let some out := align (rows ks) (rows vs) | throw .alignment
  return out

end Silmaril.Formats.Parquet.MapPage.V2Plain
