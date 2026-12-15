module

public import Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32.Agreement
import Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Thms
import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.FixedSizeListInt32
open Silmaril.Formats.Feather.V2.ListInt32.File (parents children)
open Silmaril.Formats.Feather.Lattice.Lossless.FixedSizeListInt32

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

public theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok (a.batches[i]?.map fun x => (a.field, x)) := by
  obtain ⟨_, ⟨w⟩, rest⟩ := h
  have r := (File.whole_iff w a).mpr rest
  exact ⟨r, fun _ => File.read_indexed w r⟩

public theorem admitted_iff (w : File.IndexAt limits.ipc input ix) :
    Admitted limits input a ↔ File.read limits input = .ok a :=
  ⟨fun h => (native h).1, fun r => ⟨ix, ⟨w⟩, (File.whole_iff w a).mp r⟩⟩

public theorem common_iff (left : Admitted limits input a) (right : Admitted other data b) :
    (File.read limits input).map observe = (File.read other data).map observe ↔
      a.field = b.field ∧ parents a.batches = parents b.batches ∧ flat a = flat b := by
  rw [(native left).1, (native right).1]
  simpa [Except.map] using same_iff a b

public theorem present_length (h : Admitted limits input a) {xs : List (Option Int32)}
    (visible : some xs ∈ flat a) : xs.length = a.field.listSize := by
  obtain ⟨ix, _, field, blocks, _⟩ := h
  obtain ⟨batch, mem, slot⟩ := List.mem_flatMap.mp visible
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have hb := blocks.get (hi.trans_eq blocks.length_eq.symm) hi
  obtain ⟨_, _, _, _, _, _, rows⟩ := hb
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem slot
  rw [field]
  exact (parent_slot rows ⟨j, hj⟩).2 xs eq

public theorem physical_count (h : Admitted limits input a) :
    children a.batches = (observe a).rowCount * a.field.listSize := by
  obtain ⟨ix, _, field, blocks, _⟩ := h
  rw [height, field]
  exact File.total_count blocks

public theorem same_children (left : Admitted limits input a) (right : Admitted other data b)
    (eq : observe a = observe b) : children a.batches = children b.batches := by
  have field := ((same_iff a b).mp eq).1
  rw [physical_count left, physical_count right, eq, field]

private theorem layout_eq {l r : Layout} (h : record l = record r) : l = r := by
  cases l; cases r
  simp [record, Layout.buffers] at h ⊢
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

public theorem storage (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {block : FileBlock} (mem : block ∈ ix.blocks) {layout : Layout}
    (frame : FrameAt { ipc := limits.ipc } input block.offset (block.metadataLength - 8) block.bodyLength layout) :
    4 * layout.child.length ≤
      (Silmaril.Formats.Arrow.Body.sliceBuffer (input.slice (block.offset + block.metadataLength) block.bodyLength)
        layout.childValues).len := by
  obtain ⟨_, rs, _⟩ := (File.whole_iff w a).mp (native h).1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have hj := hi.trans_eq rs.length_eq
  have block : File.BlockAt limits.ipc ix.field.listSize input ix.blocks[i] a.batches[i] := rs.get hi hj
  obtain ⟨_, size, _, ly, ⟨fr⟩, _, slots⟩ := block
  rw [← size, Nat.add_sub_cancel_left] at frame
  have md := Except.ok.inj ((Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record fr.metadata).symm.trans
    (Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record frame.metadata))
  have same : ly = layout := layout_eq (by simpa using md)
  rw [same] at slots
  exact (spans slots).2.2.1

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.FixedSizeListInt32
