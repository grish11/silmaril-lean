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
variable {src : Bytes} {name : String} {parts : Groups} {term : Arrow.Events.Termination Failure}

public theorem project (obs : Observes r l src name parts term) :
    read r l src = finish name parts term := by
  have groups (i : Fin (signature name).width) :
      ((parts.map (table name)).map AlignedColumns.ofRows).map (·.values i) = parts := by
    simp only [List.map_map, Function.comp_def, (MapFile.V2Plain.batch name _ i).2, List.map_id']
  unfold ToArrow.read
  rw [obs.1]
  simp only [show (signature name).width = 1 from rfl, ↓reduceDIte, groups]
  rfl

public theorem eos (f : File l r) (bound : f.toOrigin.admitted) (ok : Admitted f.parts) :
    Exact (read r l f.bytes) f.names.outer f.parts ok := by
  rw [project (MapFile.V2Plain.eos f bound), finish, dite_eq_left ok]
  exact ⟨rfl, rfl⟩

public theorem duplicate_iff (f : File l r) (bound : f.toOrigin.admitted) :
    read r l f.bytes = .error .duplicate ↔ ¬ Admitted f.parts := by
  rw [project (MapFile.V2Plain.eos f bound)]
  by_cases h : Admitted f.parts <;> simp [finish, h, events]

public theorem absent (o : Origin l r) (bound : o.admitted) (noGroups : o.metadata.rowGroups = []) :
    Exact (read r l o.bytes) o.names.outer [] (by simp [Admitted]) := by
  let f : File l r := ⟨o, [], by rw [noGroups]; exact .nil⟩
  exact eos f bound (by simp [Admitted, f])

public theorem source_error {err : Failure} (obs : Observes r l src name parts (.readError err)) :
    read r l src = .error (.reading err parts) := by
  rw [project obs]
  rfl

public theorem alignment_error (o : Origin l r) (bound : o.admitted)
    {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : Groups}
    (earlier : List.Forall₂ o.Group before done) {b : Binding}
    (h : Local o.names o.footer.start g b) {ks vs : MapPage.V2Plain.Pages}
    (k : MapPage.V2Plain.Chunk .key o.bytes (leaf l.file b.keys) ks)
    (v : MapPage.V2Plain.Chunk .value o.bytes (leaf l.file b.values) vs)
    (different : (MapPage.V2Plain.rows ks).map MapPage.V2Plain.shape ≠
      (MapPage.V2Plain.rows vs).map MapPage.V2Plain.shape) :
    read r l o.bytes = .error (.reading (.group before.length (.pair .alignment)) done) := by
  have bad := MapFile.V2Plain.alignment_error o h k v different
  exact source_error (prefix_error o bound order earlier bad).2

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow
