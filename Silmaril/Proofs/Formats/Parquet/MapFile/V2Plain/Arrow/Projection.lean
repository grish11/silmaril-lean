module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
import Silmaril.Formats.Parquet.MapFile.V2Plain.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Semantics.Relational.Table.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow

open Silmaril.Formats Parquet MapFile.V2Plain MapFile.V2Plain.ToArrow
open Arrow.RecursiveSchema.Stream
open Silmaril.Relational

variable {l : Limits} {r : Root}

public theorem names (o : Origin l r) :
    o.metadata.schema[1]? = some o.names.parent ∧ o.metadata.schema[2]? = some wrapper ∧
    o.metadata.schema[3]? = some keyNode ∧ o.metadata.schema[4]? = some valueNode ∧
    Events.declarations (Events.signature (schema o.names.outer).fields) =
      [(some o.names.parent.name, .node (some o.names.parent.name) true (.map false)
        [.node (some "entries") false .struct
          [.node (some keyNode.name) false .int32 [], .node (some valueNode.name) true .int32 []]])] := by
  obtain ⟨_, wire⟩ := o.wire
  rw [wire.schema, Events.declarations_signature]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem lookup_eq (k : Int32) (xs : List Entry) (unique : Unique (some xs)) :
    find k xs = lookup k xs := by
  change (xs.map Prod.fst).Nodup at unique
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨q, v⟩ := pair
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases same : q = k
    · subst q
      have last : ∀ e ∈ rest, e.1 ≠ k := by
        intro e mem eq
        exact fresh (List.mem_map.mpr ⟨e, mem, eq⟩)
      simpa [find] using (last_wins k v [] rest last).symm
    · simpa [find, lookup, same] using ih tail

public theorem erase_batch (name : String) (rs : List Row) (ok : ∀ row ∈ rs, Unique row) :
    Events.eraseBatchWith (ToArrow.batch name rs ok) = observation rs :=
  Events.eraseBatchWith_ofBatchWith _ _ _ (by simp [observation])

public theorem erase_groups (name : String) (parts : Groups) (ok : Admitted parts) :
    (batches name parts ok).map Events.eraseBatchWith = parts.map observation := by
  simp [batches, List.map_map, Function.comp_def, erase_batch]

public theorem erase_table (name : String) (parts : Groups) (ok : Admitted parts) :
    ((batches name parts ok).flatMap (·.toRows)).map Events.untypeRow =
      (observation parts.flatten).rows := by
  have h := congrArg (fun xs => xs.flatMap Arrow.RecursiveSchema.Batch.Rows.Observation.rows)
    (erase_groups name parts ok)
  simpa [List.flatMap_map, List.map_flatMap, Events.eraseBatchWith, observation,
    List.map_flatten, List.flatMap, Function.comp_def] using h

public theorem cuts (f : File l r) (ok : Admitted f.parts) :
    (batches f.names.outer f.parts ok).map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) := by
  rw [← (counts f.toOrigin f.ordered).1]
  have h := congrArg (List.map Arrow.RecursiveSchema.Batch.Rows.Observation.rowCount)
    (erase_groups f.names.outer f.parts ok)
  simpa [List.map_map, Function.comp_def, Events.eraseBatchWith, observation] using h

public theorem empty_group (f : File l r) (ok : Admitted f.parts)
    (i : Nat) (hi : i < f.metadata.rowGroups.length) (zero : f.metadata.rowGroups[i].numRows = 0) :
    ∃ hp : i < f.parts.length, f.parts[i] = [] ∧
      ((batches f.names.outer f.parts ok).map Events.eraseBatchWith)[i]? = some (observation []) := by
  obtain ⟨hp, _, _, _, w⟩ := group_at f i hi
  have empty := (zero_rows f.toOrigin w zero).1
  exact ⟨hp, empty, by simp [erase_groups, hp, empty]⟩

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow
