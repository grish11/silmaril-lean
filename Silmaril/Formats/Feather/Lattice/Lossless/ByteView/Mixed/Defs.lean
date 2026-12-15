module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Defs
public import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Defs
public import Silmaril.Formats.Arrow.MixedFlat.File.Window.Projection.Defs
import Silmaril.Prelude.Bytes.Thms

/-! Typed Scan for the bounded mixed uncompressed IPC V5 file profile.
The native reader keeps the [ordered fields and variadic regions](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L119).
Logical binary values compare octets independently of their storage. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed

open Silmaril.Relational Arrow.MixedFlat

abbrev Signature := Scan.Schema Field Unit

/-- The isolated file profile has no ordinary Utf8 leaf. -/
def Value : Kind → Type
  | .primitive .int32 => Int32
  | .primitive .utf8 => Empty
  | .view k => ByteView.Value k

abbrev Observation := Scan.Observation Label Value

def typed (sig : Signature) : Scan.Schema Label Kind :=
  ⟨sig.width, fun i => let f := (sig.kind i).1; ((f.name, f.nullable), f.kind)⟩

def slot : (k : Kind) → Option Events.Cell → Option (Value k)
  | .primitive .int32, some (.primitive (.int32 v)) => some v
  | .view .binary, some (.binaryView v) => some v.toList
  | .view .utf8, some (.utf8View v) => some v
  | _, _ => none

/-- On admitted columns no present cell takes the catch-all branch. -/
def Faithful (k : Kind) (xs : List (Option Events.Cell)) : Prop :=
  ∀ x ∈ xs, (slot k x).isSome = x.isSome

variable {sig : Signature}

def height (es : List (Events.Batch sig)) : Nat := (es.map (·.rowCount)).sum

def flat (es : List (Events.Batch sig)) (i : Fin sig.width) :=
  es.flatMap fun e => (e.values i).map (slot (sig.kind i).1.kind)

def columns (es : List (Events.Batch sig)) : Scan.Columns (typed sig) Value where
  rowCount := height es
  values := flat es
  length_eq i := by
    change (flat es (i : Fin sig.width)).length = height es
    induction es <;> simp_all [flat, height]
    exact AlignedColumns.length_eq _ _

def observe (es : List (Events.Batch sig)) : Observation :=
  .ofColumns (typed sig) (columns es)

def lift (p : Scan.Projection sig) : Scan.Projection (typed sig) :=
  ⟨p.width, p.index⟩

def project (es : List (Events.Batch sig)) (p : Scan.Projection sig) : Observation :=
  ⟨(lift p).schema, (lift p).project (columns es).toRows⟩

/-- Exact native column lookup. Admitted events have a column at every
position, including in a zero-row record. -/
def nativeSlots (fs : List Field) (rs : List Observed) (i : Fin fs.length) :=
  rs.flatMap fun r =>
    ((r.columns[i.val]?.map fun pair => Events.cells pair.2).getD []).map (slot fs[i].kind)

/-- Logical view bytes, counted per occurrence. Int32 cells count toward
the row/cell budgets but do not contribute view bytes. -/
def visible : (k : Kind) → List (Option (Value k)) → Nat
  | .view k, xs => ByteView.visible k xs
  | .primitive _, _ => 0

def charges (fs : List Field) (rs : List Observed) : List Nat :=
  List.ofFn fun i => visible fs[i].kind (nativeSlots fs rs i)

def Admitted (limits : Limits) {input : KBytes} (ix : File.Index input)
    (rs : List Observed) (es : List (Events.Batch (Events.schema ix.footer.fields))) : Prop :=
  Nonempty (V2.ByteView.Mixed.File.IndexAt limits.observation.ipc ix) ∧
    V2.ByteView.Mixed.File.Ordered limits ix rs ∧
    List.Forall₂ (Events.Agrees (Events.schema ix.footer.fields)) rs es

/-- The original index placed in the full carrier window. The trailer
span is measured on the slice. The footer and its absolute blocks stay put. -/
def window {input : KBytes} {ipc : Arrow.Limits} {ix : File.Index input}
    (w : V2.ByteView.Mixed.File.IndexAt ipc ix) : File.Window.Index input 0 input.len where
  bounds := ⟨Nat.zero_le _, le_rfl, rfl, ix.span.source⟩
  span := ⟨ix.span.start, ix.span.length, by simpa [KBytes.len_slice] using ix.span.extent,
    ix.span.aligned, ix.span.positive, by exact KBytes.wf_slice _ _ _ ix.span.source (by simp)⟩
  footer := ix.footer
  schemaSize := ix.schemaSize
  schemaFits := w.source.before
  fits := by simpa using ix.fits

/-- The full-window position check on an event signature. -/
def check (s : Signature) (ns : List Nat) : Option (Scan.Projection s) := do
  let indices ← ns.mapM fun n => if h : n < s.width then some ⟨n, h⟩ else none
  return Scan.Projection.ofArray indices.toArray

/-- Proof-only eager observation. Source errors take priority. A successful
drain followed by an invalid position gives `.ok none`. Use on this profile
only, since ordinary Utf8 is outside the typed interpretation. -/
def eager (limits : Limits) (input : KBytes) (ns : List Nat) :
    Except File.Events.Error (Option Observation) :=
  (File.Events.read limits input).map fun src =>
    (check src.1 ns).map (project src.2.batches)

end Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed
