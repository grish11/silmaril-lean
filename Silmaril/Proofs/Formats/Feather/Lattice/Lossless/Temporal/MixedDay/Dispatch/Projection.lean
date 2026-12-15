module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Thms
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch

open Silmaril.Relational
open Silmaril.Formats Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal (rowCount)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

private theorem projected_column (x : Ordered.Observation) (p : Scan.Projection x.schema)
    (i : Fin p.width) :
    (Ordered.toColumns ⟨p.schema, p.project x.rows⟩)[i.val]? =
      (Ordered.toColumns x)[(p.index i).val]? := by
  unfold Ordered.toColumns
  simp [Scan.Projection.schema, AlignedColumns.ofRows, Scan.Projection.project,
    i.isLt, (p.index i).isLt]
  erw [List.map_map]
  rfl

public theorem projection {schema : Arrow.SchemaReader.Schema} {storage : Arrow.MixedFlat.Timestamp.Stream}
    {x : Ordered.Observation} (rep : Represents schema storage x) (p : Scan.Projection x.schema) :
    let y : Ordered.Observation := ⟨p.schema, p.project x.rows⟩
    y.rowCount = rowCount storage ∧ y.schema.width = p.width ∧
      ∀ i : Fin p.width, ∃ src c,
        schema.fields[(p.index i).val]? = some src ∧
          (Ordered.toColumns y)[i.val]? = some c ∧ ColumnAt storage.batches (p.index i).val src c := by
  obtain ⟨height, width, columns⟩ := observations rep
  refine ⟨(p.length_project x.rows).trans height, rfl, fun i => ?_⟩
  have hi : (p.index i).val < schema.fields.length := (p.index i).isLt.trans_eq width
  obtain ⟨c, pos, col⟩ := columns _ hi
  exact ⟨_, c, List.getElem?_eq_getElem hi, (projected_column x p i).trans pos, col⟩

public theorem project_eq {x y : Ordered.Observation} (same : x = y)
    (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Ordered.Observation) = ⟨q.schema, q.project y.rows⟩ := by
  subst y
  rcases p with ⟨n, f⟩
  rcases q with ⟨m, g⟩
  have width : n = m := by simpa using congrArg List.length positions
  subst m
  have eq : f = g := by
    funext i
    apply Fin.ext
    simpa [i.isLt] using congrArg (fun xs : List Nat => xs[i.val]?) positions
  subst g
  rfl

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch
