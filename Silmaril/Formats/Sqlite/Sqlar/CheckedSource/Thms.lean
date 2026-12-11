module

public import Silmaril.Prelude.Recognizer.Defs
public import Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Defs
public import Silmaril.Formats.Sqlite.Record.Stream.Defs
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
import Silmaril.Formats.Sqlite.BTree.Query.Ordered.Thms
import Silmaril.Proofs.Formats.Sqlite.Sqlar.CheckedSource.Read

public section
namespace Silmaril.Formats.Sqlite.Sqlar.CheckedSource

open BTree.Wire.Tree (Entry)
variable {α : Type} [PageRead.ByteSource α] [PageRead.Extent α]

theorem rows_iff (src : α) (a : Trees) (rows : List Row) :
    rows? src a = some rows ↔ Represents src a rows :=
  Proofs.Formats.Sqlite.Sqlar.CheckedSource.rows_iff src a rows

/-- A different successful annotator cannot change the archive. -/
theorem Represents.unique {src : α} {a b : Trees} {xs ys : List Row}
    (h : Represents src a xs) (k : Represents src b ys) : a = b ∧ xs = ys :=
  Proofs.Formats.Sqlite.Sqlar.CheckedSource.unique h k

/-- Projection preserves all slots in strictly increasing rowid order. -/
theorem Represents.ordered {src : α} {a : Trees} {rows : List Row} (h : Represents src a rows) :
    ∃ slots, BTree.Query.tableEntries? .utf8 a.archive.entries = some slots ∧
      slots.Pairwise (fun x y => x.1 < y.1) ∧
      List.Forall₂ (fun s r => Native.row? s.2 = some r) slots rows := by
  obtain ⟨_, _, _, _, _, _, slots, _, _, _, _, _, _, _, _, ord, dec, proj⟩ := h
  exact ⟨slots, dec, BTree.Query.tableEntries?_ordered ord dec, proj⟩

theorem Represents.record_replay {src : α} {a : Trees} {rows : List Row} {r : Row}
    (h : Represents src a rows) (mem : r ∈ rows) :
    ∃ id payload record fields, Entry.tableRow id payload ∈ a.archive.entries ∧
      Record.parsePrefix? payload.length payload = some (record, []) ∧
      record.deparse = payload ∧ record.values? .utf8 = some fields ∧
      fields.toList = Native.columns r :=
  Proofs.Formats.Sqlite.Sqlar.CheckedSource.record_replay h mem

theorem observe_iff (src : α) (a : Trees) (o : Logical.Observations) :
    observe? src a = some o ↔
      ∃ rows, Represents src a rows ∧ ({ archive := rows } : Logical.Observations) = o := by
  simp only [observe?, Option.map_eq_some_iff, rows_iff]

/-- Project the entire ordered row witness into an archive-only observation. -/
theorem observe_graph (src : α) :
    Recognizer.graph (observe? src) =
      Recognizer.project (fun rows => ({ archive := rows } : Logical.Observations))
        (Represents src) :=
  funext fun a => funext fun o => propext (observe_iff src a o)

/-- A successful read can be replayed on any representation of the same
extent that preserves positive byte evidence inside it. -/
theorem observe_transfer {β : Type} [PageRead.ByteSource β] [PageRead.Extent β]
    {src : α} {dst : β} {a : Trees} {o : Logical.Observations}
    (size : PageRead.Extent.length src = PageRead.Extent.length dst)
    (keep : ∀ i < PageRead.Extent.length src, ∀ b,
      PageRead.ByteSource.byte? src i = some b → PageRead.ByteSource.byte? dst i = some b)
    (read : observe? src a = some o) : observe? dst a = some o := by
  obtain ⟨rs, ⟨bs, len, bytes, rest⟩, ho⟩ := (observe_iff ..).mp read
  refine (observe_iff ..).mpr ⟨rs, ⟨bs, len.trans size, fun i hi => ?_, rest⟩, ho⟩
  simpa [hi] using keep i (len ▸ hi) _ ((bytes i hi).trans (getElem?_pos bs i hi))

theorem observe_facts {src : α} {a : Trees} {o : Logical.Observations}
    (read : observe? src a = some o) (f : Logical.Fact) :
    Logical.facts o f ↔ f = .complete o.archive := by
  obtain ⟨_, _, rfl⟩ := (observe_iff ..).mp read
  cases f <;> simp [Logical.observations_facts]
  exact eq_comm

/-- No assertion about the destination is needed to transfer a success
to a consistent world with this complete archive. -/
theorem observe_sound {β : Type} [Logical.Backend β] {b : β} (sound : Logical.Backend.Sound b)
    {src : α} {a : Trees} {o : Logical.Observations}
    (read : observe? src a = some o) {w : Logical.World} (archive : w.has (.complete o.archive))
    {l : Logical.Limits} {q : Request} {v : Logical.Value}
    (ok : Logical.evalUsing b l q o = .ok (.ok v)) : Logical.Spec l q w (.ok v) := by
  apply Logical.evalUsing_subobserver sound _ ok
  intro f h
  rwa [(observe_facts read f).mp h]

end Silmaril.Formats.Sqlite.Sqlar.CheckedSource
