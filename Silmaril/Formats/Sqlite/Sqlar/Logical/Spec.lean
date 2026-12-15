module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Facts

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
inductive Action (q : Request) (a : Facts) (rows : List Row) (chosen : List Entry) :
    Result → Prop where
  | list : q.op = .list → Action q a rows chosen (.ok (.listed (chosen.map Entry.row)))
  | remove : q.op = .remove → q.dryrun = false →
      Action q a rows chosen (.ok (.removed (chosen.map Entry.row)
        (rows.filter fun r => !picks q r)))
  | previewRemove : q.op = .remove → q.dryrun = true →
      Action q a rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | unsafeLink : q.op = .extract → (∃ e ∈ chosen, safeLink chosen e = false) →
      Action q a rows chosen (.error .unsafeLink)
  | previewExtract : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = true →
      Action q a rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | occupied : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∃ e ∈ chosen, a.Occupied (top e.row.name)) →
      Action q a rows chosen (.error .occupied)
  | insufficient : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∀ e ∈ chosen, ¬a.Occupied (top e.row.name)) →
      (∃ e ∈ chosen, ¬a (.vacant (top e.row.name))) →
      Action q a rows chosen (.error .insufficientObservations)
  | extract : q.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      q.dryrun = false → (∀ e ∈ chosen, ¬a.Occupied (top e.row.name)) →
      (∀ e ∈ chosen, a (.vacant (top e.row.name))) →
      Action q a rows chosen (.ok (.extracted (chosen.map fun e => e.row.name)
        (chosen.map Entry.pathNode)))

/-- The archive witness must be complete even for selective operations. -/
inductive Rules (l : Limits) (q : Request) (a : Facts) : Result → Prop where
  | unsupported : q.op.adds → Rules l q a (.error .unsupported)
  | missing : q.op.adds = false → (¬∃ xs, a (.complete xs)) →
      Rules l q a (.error .insufficientObservations)
  | limit {xs} : q.op.adds = false → a (.complete xs) → ¬WithinRows l q xs →
      Rules l q a (.error .limit)
  | invalidMember {xs} : q.op.adds = false → a (.complete xs) → WithinRows l q xs →
      (¬∃ es, Reads (xs.mergeSort byName) es) → Rules l q a (.error .invalidMember)
  | conflict {xs es} : q.op.adds = false → a (.complete xs) → WithinRows l q xs →
      Reads (xs.mergeSort byName) es →
      ¬xs.Pairwise (fun r s => coexist r s = true) → Rules l q a (.error .conflict)
  | badSelector {xs es} : q.op.adds = false → a (.complete xs) → WithinRows l q xs →
      Reads (xs.mergeSort byName) es → xs.Pairwise (fun r s => coexist r s = true) →
      selectorsValid q xs = false → Rules l q a (.error .badSelector)
  | accepted {xs es out} : q.op.adds = false → a (.complete xs) → WithinRows l q xs →
      Reads (xs.mergeSort byName) es → xs.Pairwise (fun r s => coexist r s = true) →
      selectorsValid q xs →
      Action q a (xs.mergeSort byName) (es.filter fun e => picks q e.row) out →
      Rules l q a out

/-- Relates syntax and an arbitrary consistent semantic world to an outcome. -/
def Spec (l : Limits) (q : Request) (w : World) (out : Result) : Prop :=
  Rules l q w.has out

end Silmaril.Formats.Sqlite.Sqlar.Logical
