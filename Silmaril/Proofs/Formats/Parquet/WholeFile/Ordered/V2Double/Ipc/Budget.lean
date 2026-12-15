module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Double Parquet.WholeFile.Ordered.V2Double.Ipc
open Parquet.WholeFile.Ordered.V2Double.Ipc.Record (fields)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

public theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.schema.ipc.batches ∧
      ns.sum ≤ o.totalRows ∧ s.width * ns.sum ≤ o.totalCells ∧ wireSize s ns ≤ o.maxBytes := by
  by_cases b : o.arrow.schema.ipc.batches < ns.length
  · simp [preflight, b, Nat.not_le.mpr b, bind, Except.bind, throw, throwThe]
  by_cases r : o.totalRows < ns.sum
  · simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, Nat.not_le.mpr r,
      Except.mapError, bind, Except.bind]
  by_cases c : o.totalCells < s.width * ns.sum
  · simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, c, Nat.not_le.mpr c,
      Except.mapError, bind, Except.bind]
  simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, c, Nat.le_of_not_gt b,
    Nat.le_of_not_gt r, Nat.le_of_not_gt c, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    read o bytes = .ok (fields s, gs.map batch) ∧
    gs.length ≤ o.arrow.schema.ipc.batches ∧ (cuts gs).sum ≤ o.totalRows ∧
      s.width * (cuts gs).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold emit at ok
  cases check : preflight o s (cuts gs) with
  | error e => simp [check, bind, Except.bind] at ok
  | ok v =>
    obtain ⟨count, rows, cells, _⟩ := (preflight_iff _).mp check
    simp only [check, bind, Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i val readback
    split at ok <;> try contradiction
    rename_i exactRows
    cases Except.ok.inj ok
    refine ⟨readback.trans (congrArg Except.ok exactRows), by simpa [cuts] using count, rows, cells, ?_⟩
    unfold Parquet.WholeFile.Ordered.V2Double.Ipc.read at readback
    split at readback
    · contradiction
    · omega

variable {l : Limits} {r : Root}

public theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      read o bytes = .ok (fields got, groups.map batch) ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold convert at ok
  cases opened : readAll l s source with
  | error e => simp [opened] at ok
  | ok event =>
    obtain ⟨got, groups, term⟩ := event
    rw [opened] at ok
    cases term <;> try contradiction
    exact ⟨got, groups, rfl, emit_checked ok⟩

public theorem position (g : Scan.Columns s Cell) (i : Fin s.width) :
    (fields s)[i.val]? = some ⟨(s.kind i).1, (s.kind i).2 == .optional⟩ ∧
      (batch g).rows.map (·[i.val]?) = (g.values i).map some := by
  refine ⟨by simp [fields], ?_⟩
  simp only [batch, List.map_map, Function.comp_def, Parquet.WholeFile.Ordered.V2Double.Ipc.Record.observe]
  apply List.ext_getElem (by simp [AlignedColumns.toRows, g.length_eq])
  intro j hj hk
  rw [List.getElem_map, List.getElem_map]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  rw [Parquet.WholeFile.Ordered.toRows_cell]

public theorem flatten {l : Limits} {r : Root} (f : File l r) :
    (f.groups.map batch).flatMap Batch.rows = f.denote.rows.map List.ofFn := by
  simp only [File.denote, List.map_flatten, List.flatMap, List.map_map, Function.comp_def, batch]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc
