module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs
import Silmaril.Semantics.Relational.Table.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
open WholeFile.Ordered.V2Plain hiding File

variable {l : Limits} {s : Bytes} {footerStart n : Nat} {f : FlatScan.Field} {m : Footer.ColumnMetadata}

private theorem mask {defs : Bytes} {xs : List (Option Int32)}
    (w : FlatPage.MaskWire f.layout xs.length defs (xs.map Option.isSome))
    (req : f.layout = .required) {x : Option Int32} (mem : x ∈ xs) : x.isSome := by
  rw [req] at w
  have h := List.mem_map_of_mem (f := Option.isSome) mem
  rw [w.2] at h
  exact (List.mem_replicate.mp h).2

public theorem present {chunk : Chunk} (w : chunk.Wire l s footerStart f n m) (req : f.layout = .required)
    {x : Option Int32} (mem : x ∈ chunk.slots) : x.isSome := by
  cases chunk with
  | snappyPlain _ bs =>
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp mem
    exact mask (w.1.data b hb).wire.mask req hx
  | prior c =>
    cases c with
    | snappy _ _ bs =>
      obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp mem
      exact mask (w.1.data b hb).mask req hx
    | uncompressed u =>
      cases u with
      | plain _ bs =>
        obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp mem
        exact mask (w.data b hb).mask req hx
      | dictionary _ _ bs =>
        obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp mem
        have block := w.data b hb
        cases b <;> exact mask block.mask req hx

public theorem required (file : File l) :
    ∀ g ∈ file.parts.map (columns file.fields), Binary.RequiredSlots (identity file.fields) g := by
  intro g mem i req x hx
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrs
  have group := file.ordered.get (file.ordered.length_eq.symm ▸ hj) hj
  obtain ⟨_, c, _, w, slots⟩ := group i
  change layout file.fields[i.val].layout = .required at req
  have leaf : file.fields[i.val].layout = .required := by
    cases h : file.fields[i.val].layout <;> simp_all [layout]
  have member : x ∈ c.slots := slots ▸ hx
  exact present w leaf member

public theorem descriptor (fs : List FlatScan.Field) : Binary.schema (identity fs) = schema fs := by
  unfold Binary.schema schema
  congr 1
  apply List.ext_getElem
  · simp [identity, physical, Scan.Projection.id]
  · intro k h₁ h₂
    have lt : k < fs.length := by simpa using h₂
    simp only [List.getElem_ofFn, List.getElem_map]
    change Binary.field (fs[k].name, .int32 (layout fs[k].layout)) = _
    cases fs[k].layout <;> rfl

public theorem group (fs : List FlatScan.Field) (rs : V2.Rows fs) :
    Binary.batch (identity fs) (columns fs rs) = batch fs rs := by
  let physicalRows : Scan.Table (physical fs) WholeFile.Value := rs
  have same : (columns fs rs).toRows = physicalRows := AlignedColumns.toRows_ofRows physicalRows
  unfold Binary.batch
  rw [same]
  rfl

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
