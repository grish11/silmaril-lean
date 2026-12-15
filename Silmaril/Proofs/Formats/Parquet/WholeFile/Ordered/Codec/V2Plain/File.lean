module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Page
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Column
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
open Ordered.V2Plain (leaf open_bound sequenceFin_complete)
open Ordered.Codec (readGroup readBound)

public theorem file_required {limits : Int32ByteArrayGroup.Limits} (file : File limits) (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups)
    (i : Fin file.schema.width) (req : (file.schema.kind i).2.layout = .required)
    (v : Option (Value (file.schema.kind i).2)) (hv : v ∈ g.values i) : v.isSome := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mem
  have group := file.ordered.get (file.ordered.length_eq.symm ▸ hn) hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, slots, eq⟩ := group.2 i
  erw [eq] at hv
  obtain ⟨xs, page, hx⟩ := List.mem_flatten.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem page
  obtain ⟨_, _, _, _, _, _, _, _, _, layout, mask, _⟩ := (slots.get (slots.length_eq.symm ▸ hj) hj).1
  rw [req] at layout
  cases Option.some.inj layout
  exact List.all_eq_true.mp (required_mask mask).2.2 v hx

public theorem readGroups_complete {limits : Int32ByteArrayGroup.Limits} (file : File limits) :
    ∃ (c : Ordered.Checked) (eq : file.schema = c.schema),
      Ordered.openFile limits file.bytes = .ok c ∧
      (List.range c.snapshot.groupCount).mapM (Ordered.Codec.readGroup c limits) = .ok (eq ▸ file.groups) := by
  obtain ⟨src, cap, span, m, types, framing, wire, valid, schema, order, groups, all⟩ := file
  obtain ⟨s, checked, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_typed_wire (Failure := Unit) framing wire valid
  obtain ⟨root, leaves, shape, _, _, _, arity, _, names, typed⟩ := valid.schema
  have shape' := congrArg Footer.Metadata.schema metadata |>.trans shape
  have fields : leaves = List.ofFn (fun i => leaf (schema.kind i)) := by simpa [shape] using order
  have flat : FlatProjection.Events.FlatSchema s.metadata.schema := by
    refine ⟨root, leaves, shape', arity, names, ?_⟩
    intro l hl
    obtain ⟨t, rest⟩ := typed l hl
    exact ⟨by simp [t], rest⟩
  let b (i : Fin schema.width) : FlatColumn.Binding s (Ordered.selection (schema.kind i)) :=
    ⟨i.val, leaf (schema.kind i), by rw [metadata, ← List.getElem?_tail]; simp [order], rfl, rfl, rfl⟩
  obtain ⟨c, opened, same, eq, _⟩ := open_bound cap checked shape' arity fields b
    (fun i => FlatProjection.Events.bindColumn_complete flat (b i)) (fun _ => rfl)
  subst s
  subst schema
  obtain ⟨size, lookup⟩ := Snapshot.check_groups checked
  rw [metadata] at size lookup
  have reads : (List.range c.snapshot.groupCount).mapM (readGroup c limits) = .ok groups := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_of_length_eq_of_get (by simp [size, all.length_eq])
    intro j _ hj
    simp only [List.get_eq_getElem, List.getElem_range]
    have hg : j < m.rowGroups.length := all.length_eq.symm ▸ hj
    have found := (lookup j).trans (List.getElem?_eq_getElem hg)
    obtain ⟨count, cols⟩ := all.get hg hj
    have seq : Ordered.sequenceFin (β := fun i => List (Option (Value (c.schema.kind i).2)))
        (fun i => readBound limits j (c.bound.get i)) = .ok groups[j].values := by
      apply sequenceFin_complete
      intro i
      obtain ⟨chunk, at_, col⟩ := cols i
      have pos : (c.binding i).columnOrdinal = i.val := c.positions _ i.isLt
      have loc : m.schema.tail[i.val]? = some (leaf (c.schema.kind i)) := by simp [order]
      have pair := congrArg (fun xs => xs[i.val]?) (valid.groups _ (List.getElem_mem hg)).2.2.1
      simp only [List.get_eq_getElem] at at_ count col
      simp only [List.getElem?_map, at_, loc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
      rw [shape, List.tail_cons] at loc
      have physical := (typed _ (List.mem_of_getElem? loc)).1
      exact readBound_complete (c.binding i) found (by rw [pos]; exact at_) pair.1
        (pair.2.trans (Option.some.inj physical).symm) ((groups[j].length_eq i).trans count)
        (by rw [bytes, footer]; exact col)
    simp only [List.get_eq_getElem] at count
    simp only [readGroup, found, seq, bind, Except.bind, ← count, dite_eq_left groups[j].length_eq, pure, Except.pure]
  exact ⟨c, rfl, opened, reads⟩

public theorem readFile_complete {limits : Int32ByteArrayGroup.Limits} (file : File limits) :
    Ordered.Codec.readFile limits file.bytes = .ok file.denote := by
  obtain ⟨c, eq, opened, reads⟩ := readGroups_complete file
  cases file
  dsimp only at eq
  cases eq
  simp only [Ordered.Codec.readFile, File.denote, opened, reads, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
