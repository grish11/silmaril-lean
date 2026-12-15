module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Float Parquet.WholeFile.Ordered.V2Float.Ipc
open Arrow.MetadataWriter
open Float32Schema (Words)

variable {s : Schema} (g : Scan.Columns s Cell)

public theorem declarations : (columns g).map Words.field = fields s := by
  simp [columns, fields, List.map_ofFn, Function.comp_def]

public theorem shape (present : Required g) : Float32Schema.Shape g.rowCount (columns g) := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  refine ⟨g.length_eq i, fun req => present i ?_⟩
  cases h : (s.kind i).2 <;> simp [field, h] at req ⊢

private theorem transpose (n : Nat) (cs : List Words) (h : ∀ c ∈ cs, c.slots.length = n) :
    Float32Schema.observe n cs = List.ofFn fun j : Fin n => cs.map fun c => c.slots[j.val]?.join := by
  induction cs with
  | nil =>
    simp only [Float32Schema.observe, List.map_nil, List.foldr_nil]
    exact List.ext_getElem (by simp) (by simp)
  | cons c cs ih =>
    have len := h c (.head _)
    change List.zipWith List.cons c.slots (Float32Schema.observe n cs) = _
    rw [ih (fun x hx => h x (.tail _ hx))]
    apply List.ext_getElem (by simp [len])
    intro j _ hj
    have lt : j < c.slots.length := by simpa [len] using hj
    simp [List.getElem_zipWith, lt]

public theorem observed : Float32Schema.observe g.rowCount (columns g) = (batch g).rows := by
  have lengths : ∀ c ∈ columns g, c.slots.length = g.rowCount := by
    intro c h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact g.length_eq i
  rw [transpose _ _ lengths]
  simp only [batch, AlignedColumns.toRows, List.map_ofFn, Function.comp_def, row, columns]
  congr 1
  funext j
  congr 1
  funext i
  have hi : j.val < (g.values i).length := by rw [g.length_eq]; exact j.isLt
  simp [hi]

public theorem position (i : Fin s.width) :
    (fields s)[i.val]? = some ⟨(s.kind i).1, (s.kind i).2 == .optional⟩ ∧
      (batch g).rows.map (·[i.val]?) = (g.values i).map some := by
  refine ⟨by simp [fields, field], ?_⟩
  simp only [batch, List.map_map, Function.comp_def, row]
  apply List.ext_getElem (by simp [AlignedColumns.toRows, g.length_eq])
  intro j hj hk
  rw [List.getElem_map, List.getElem_map]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  rw [Parquet.WholeFile.Ordered.toRows_cell]

public theorem flatten {l : Limits} {r : Root} (f : File l r) :
    (f.groups.map batch).flatMap Batch.rows = f.denote.rows.map row := by
  simp only [File.denote, List.map_flatten, List.flatMap, List.map_map, Function.comp_def, batch]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc
