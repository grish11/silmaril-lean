module

public import Silmaril.Formats.Feather.Lattice.Lossless.ListInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ListInt32.Agreement
import Silmaril.Formats.Feather.V2.ListInt32.File.Thms
import Silmaril.Formats.Feather.V2.ListInt32.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ListInt32

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.ListInt32
open Silmaril.Formats.Feather.V2.ListInt32
open Silmaril.Formats.Feather.Lattice.Lossless.ListInt32

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : Stream.Observed}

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
      a.field = b.field ∧ File.parents a.batches = File.parents b.batches ∧ flat a = flat b := by
  rw [(native left).1, (native right).1]
  simpa [Except.map] using same_iff a b

private theorem layout_eq {l r : Stream.Layout} (h : record l = record r) : l = r := by
  cases l; cases r
  simp [record, Stream.Layout.buffers] at h ⊢
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

public theorem storage (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {block : FileBlock} (mem : block ∈ ix.blocks) {layout : Stream.Layout}
    (frame : FrameAt { ipc := limits.ipc } input block.offset (block.metadataLength - 8) block.bodyLength layout) :
    4 * layout.child.length ≤
      (Silmaril.Formats.Arrow.Body.sliceBuffer (input.slice (block.offset + block.metadataLength) block.bodyLength)
        layout.childValues).len := by
  obtain ⟨_, rs, _⟩ := (File.whole_iff w a).mp (native h).1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have hj := hi.trans_eq rs.length_eq
  have block : File.BlockAt limits.ipc input ix.blocks[i] a.batches[i] := rs.get hi hj
  obtain ⟨_, size, _, ly, ⟨fr⟩, _, slots⟩ := block
  rw [← size, Nat.add_sub_cancel_left] at frame
  have md := Except.ok.inj ((Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record fr.metadata).symm.trans
    (Silmaril.Formats.Feather.V2.Temporal.Metadata.read_record frame.metadata))
  have same : ly = layout := layout_eq (by simpa using md)
  rw [same] at slots
  exact (spans slots).1

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ListInt32
