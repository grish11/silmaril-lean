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
inductive Action (i : Input) (rows : List Row) (chosen : List Entry) : Result → Prop where
  | list : i.cmd.op = .list → Action i rows chosen (.ok (.listed (chosen.map Entry.row)))
  | remove : i.cmd.op = .remove → i.cmd.dryrun = false →
      Action i rows chosen (.ok (.removed (chosen.map Entry.row)
        (rows.filter fun r => !picks i.cmd r)))
  | previewRemove : i.cmd.op = .remove → i.cmd.dryrun = true →
      Action i rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | unsafeLink : i.cmd.op = .extract → (∃ e ∈ chosen, safeLink chosen e = false) →
      Action i rows chosen (.error .unsafeLink)
  | previewExtract : i.cmd.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      i.cmd.dryrun = true →
      Action i rows chosen (.ok (.preview (chosen.map fun e => e.row.name)))
  | occupied : i.cmd.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      i.cmd.dryrun = false → (∃ e ∈ chosen, freshRoot i e = false) →
      Action i rows chosen (.error .occupied)
  | extract : i.cmd.op = .extract → (∀ e ∈ chosen, safeLink chosen e) →
      i.cmd.dryrun = false → (∀ e ∈ chosen, freshRoot i e) →
      Action i rows chosen (.ok (.extracted (chosen.map fun e => e.row.name)
        (i.fs ++ chosen.map Entry.pathNode)))

/-- Admission errors have deterministic precedence. No outcome mentions physical rowids. -/
inductive Spec (l : Limits) (i : Input) : Result → Prop where
  | unsupported : i.cmd.op.adds → Spec l i (.error .unsupported)
  | limit : i.cmd.op.adds = false → ¬Within l i → Spec l i (.error .limit)
  | invalidMember : i.cmd.op.adds = false → Within l i →
      (¬∃ es, Reads (i.archive.mergeSort byName) es) → Spec l i (.error .invalidMember)
  | conflict {es} : i.cmd.op.adds = false → Within l i →
      Reads (i.archive.mergeSort byName) es →
      ¬i.archive.Pairwise (fun r s => coexist r s = true) → Spec l i (.error .conflict)
  | badSelector {es} : i.cmd.op.adds = false → Within l i →
      Reads (i.archive.mergeSort byName) es →
      i.archive.Pairwise (fun r s => coexist r s = true) →
      selectorsValid i = false → Spec l i (.error .badSelector)
  | accepted {es out} : i.cmd.op.adds = false → Within l i →
      Reads (i.archive.mergeSort byName) es →
      i.archive.Pairwise (fun r s => coexist r s = true) → selectorsValid i →
      Action i (i.archive.mergeSort byName) (es.filter fun e => picks i.cmd e.row) out →
      Spec l i out

end Silmaril.Formats.Sqlite.Sqlar.Logical
