module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
import all Silmaril.Formats.Arrow.MixedFlat.Defs

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed

open Silmaril.Formats.Arrow (Buffer FieldNode)
open Silmaril.Formats.Arrow.MixedFlat
open Silmaril.Formats.Feather.V2.ByteView.Mixed

private theorem assign_groups {rows : Nat} (gs : List (Group rows)) (i : Nat) :
    ∃ a, assign rows (gs.map Group.field) (gs.map Group.node)
      (gs.filterMap Group.count) (gs.flatMap Group.buffers) i = .ok a ∧ a.groups = gs := by
  induction gs generalizing i with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons g gs ih =>
    rcases g with ⟨⟨name, nullable, kind⟩, node, count, buffers, size, nulls, ck, width⟩
    have valid := And.intro size nulls
    have tail : ∃ rest, assign rows (gs.map Group.field) (gs.map Group.node) (gs.filterMap Group.count)
        ((buffers ++ gs.flatMap Group.buffers).drop (kind.baseBuffers + count.getD 0))
        (i + 1) = .ok rest ∧ rest.groups = gs := by
      rw [← width, List.drop_left]
      exact ih (i + 1)
    cases kind <;> cases count
    all_goals try contradiction
    all_goals
      first
      | rename_i k
        change ∃ a, assign rows (⟨name, nullable, .primitive k⟩ :: gs.map Group.field)
          (node :: gs.map Group.node) (gs.filterMap Group.count) (buffers ++ gs.flatMap Group.buffers) i = .ok a ∧ _
      | rename_i k n
        change ∃ a, assign rows (⟨name, nullable, .view k⟩ :: gs.map Group.field)
          (node :: gs.map Group.node) (n :: gs.filterMap Group.count) (buffers ++ gs.flatMap Group.buffers) i = .ok a ∧ _
      simp only [assign, dite_eq_left valid,
        Kind.isView, splitCount, ← width, List.take_left, dite_true]
      obtain ⟨rest, hr, eq⟩ := tail
      rw [hr]
      exact ⟨_, rfl, congrArg (_ :: ·) eq⟩

public theorem assign_eq {rows : Nat} {fs : List Field} {ns : List FieldNode}
    {cs : List Nat} {bs : List Buffer} (a : Assignment rows fs ns cs bs) (i : Nat) :
    assign rows fs ns cs bs i = .ok a := by
  have h := assign_groups a.groups i
  rw [a.fieldsExact, a.nodesExact, a.countsExact, a.buffersExact] at h
  obtain ⟨rest, hr, eq⟩ := h
  cases rest; cases a; cases eq
  exact hr

variable {limits : Limits} {fs : List Field} {m : Metadata} {body : KBytes}

public theorem bind_eq (p : Plan fs m body) (padded : body.len % 8 = 0)
    (bound : body.len ≤ limits.observation.ipc.bodyBytes) (fields : fs.length ≤ limits.observation.ipc.fields)
    (rows : m.batch.rowCount ≤ limits.observation.ipc.rows)
    (within : Within limits.observation fs.length m.batch.rowCount) :
    bindBatch limits fs m body = .ok p := by
  simp [bindBatch, p.source, p.extent, padded, Nat.not_lt.mpr bound, Nat.not_lt.mpr fields,
    Nat.not_lt.mpr rows, Silmaril.Formats.Arrow.Body.checkBudget, Nat.not_lt.mpr within.1,
    Nat.not_lt.mpr within.2, assign_eq p.assignment, p.ordered, Except.mapError,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed
