module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups

open Silmaril.Formats.Parquet
open FlatColumn.Expanded.OrderedInt32

variable {snapshot : Snapshot.Checked} {names : List String} {framing : Page.Limits}
  {leaves other : Leaves snapshot names} {parts parts' : List (List (Row names.length))}
  {rows rows' : List (Row names.length)}

theorem unique (h : Ordered framing leaves parts rows) (k : Ordered framing other parts' rows') :
    parts = parts' ∧ rows = rows' := by
  have perGroup : Relator.RightUnique (fun g rs => ∃ ls : Leaves snapshot names, GroupRows framing ls g rs) :=
    fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ => a.unique b
  have eq := perGroup.forall₂ (h.groups.imp fun _ _ a => ⟨leaves, a⟩) (k.groups.imp fun _ _ b => ⟨other, b⟩)
  exact ⟨eq, by rw [h.ordered, k.ordered, eq]⟩

theorem assembleParts {gs : List Footer.RowGroup}
    (chunks : ∀ g ∈ gs, ∃ cs vs, GroupChunks framing leaves g cs vs) :
    ∃ ps, List.Forall₂ (GroupRows framing leaves) gs ps := by
  induction gs with
  | nil => exact ⟨[], .nil⟩
  | cons g gs ih =>
    obtain ⟨_, _, head⟩ := chunks g List.mem_cons_self
    obtain ⟨rs, ok, _⟩ := head.assemble
    obtain ⟨ps, tail⟩ := ih (fun _ mem => chunks _ (List.mem_cons_of_mem _ mem))
    exact ⟨rs :: ps, .cons ok tail⟩

theorem singleton (h : Rows framing snapshot names rows) :
    ∃ ls : Leaves snapshot names, Ordered framing ls [rows] rows := by
  obtain ⟨ls, g, cs, k⟩ := h
  refine ⟨ls, ⟨?_, ?_, ?_⟩, ?_, by simp⟩
  · intro j
    have idx : j.val = 0 := by simpa [k.groups] using j.isLt
    simpa [idx, k.groups] using k.groupAt
  · simp [k.groups, k.fileRows, k.nonnegative]
  · simp [k.groups]
  · rw [k.groups]
    exact .cons ⟨cs, k.groupChunks⟩ .nil

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups
