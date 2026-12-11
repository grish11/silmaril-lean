module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Defs

/-! Relational semantics. This module has no dependency on the reference evaluator. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

/-- The sole codec premise for shorter BLOBs is the existing SQLAR `fileData`
relation, relative to the Lean zlib decoder. -/
def Payload (sz : Int) : Data → Content → Prop
  | .null, .directory => True
  | .text t, .link u => t = u
  | .blob stored, .file bytes => sz = bytes.size ∧ fileData bytes stored
  | _, _ => False

/-- A witness retains the exact rows, in order, and supplies admissible values. -/
inductive Reads : List Row → List Entry → Prop where
  | nil : Reads [] []
  | cons {r c rs es} : shape r → Payload r.sz r.data c → Reads rs es →
      Reads (r :: rs) (⟨r, c⟩ :: es)

/-- Effects and errors after archive and selector admission. -/
inductive Action (q : Request) (o : Observations) (rows : List Row) (chosen : List Entry) :
    Result → Prop where
  | list : q.op = .list → Action q o rows chosen (.ok (.listed (chosen.map Entry.row)))
  | remove : q.op = .remove → q.dryrun = false →
      Action q o rows chosen (.ok (.removed (chosen.map Entry.row)
        (rows.filter fun r => !picks q r)))
  | previewRemove : q.op = .remove → q.dryrun = true →
      Action q o rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | unsafeLink : q.op = .extract → (∃ e ∈ chosen, safeLink chosen e = false) →
      Action q o rows chosen (.error .unsafeLink)
  | previewExtract : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = true →
      Action q o rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | occupied : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∃ e ∈ chosen, occupiedRoot o e) →
      Action q o rows chosen (.error .occupied)
  | insufficient : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∀ e ∈ chosen, occupiedRoot o e = false) →
      (∃ e ∈ chosen, top e.row.name ∉ o.vacant) →
      Action q o rows chosen (.error .insufficientObservations)
  | extract : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∀ e ∈ chosen, occupiedRoot o e = false) →
      (∀ e ∈ chosen, top e.row.name ∈ o.vacant) →
      Action q o rows chosen (.ok (.extracted (chosen.map fun e => e.row.name)
        (chosen.map Entry.pathNode)))

/-- Rules over immutable observations with deterministic error precedence.
Interpreting the result against a lifetime of input views requires `Stable o v`. -/
inductive Spec (l : Limits) (q : Request) (o : Observations) : Result → Prop where
  | unsupported : q.op.adds → Spec l q o (.error .unsupported)
  | limit : q.op.adds = false → ¬Within l q o → Spec l q o (.error .limit)
  | invalidMember : q.op.adds = false → Within l q o →
      (¬∃ es, Reads (o.archive.mergeSort byName) es) → Spec l q o (.error .invalidMember)
  | conflict {es} : q.op.adds = false → Within l q o →
      Reads (o.archive.mergeSort byName) es →
      ¬o.archive.Pairwise (fun r s => coexist r s = true) → Spec l q o (.error .conflict)
  | badSelector {es} : q.op.adds = false → Within l q o →
      Reads (o.archive.mergeSort byName) es →
      o.archive.Pairwise (fun r s => coexist r s = true) →
      selectorsValid q o = false → Spec l q o (.error .badSelector)
  | accepted {es out} : q.op.adds = false → Within l q o →
      Reads (o.archive.mergeSort byName) es →
      o.archive.Pairwise (fun r s => coexist r s = true) → selectorsValid q o →
      Action q o (o.archive.mergeSort byName) (es.filter fun e => picks q e.row) out →
      Spec l q o out

end Silmaril.Formats.Sqlite.Sqlar.Logical
