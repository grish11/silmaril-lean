module

public import Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32.Agreement
import Silmaril.Formats.Feather.V2.RunEndInt32.File.Thms
import Silmaril.Formats.Feather.V2.RunEndInt32.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32

open Silmaril.Formats.Arrow (FileBlock)
open Silmaril.Formats.Arrow.ListInt32 hiding Field
open Silmaril.Formats.Feather.V2.RunEndInt32
open Silmaril.Formats.Feather.V2.RunEndInt32.File (parents children)
open Silmaril.Formats.Feather.Lattice.Lossless.RunEndInt32

variable {limits other : Stream.Limits} {input data : KBytes} {ix : File.Index}
  {a b : File.Observed}

public theorem native (h : Admitted limits input a) :
    File.read limits input = .ok a ∧
      ∀ i, File.readAt limits input i = .ok a.batches[i]? := by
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

public theorem bounds (h : Admitted limits input a) :
    (observe a).rowCount ≤ limits.totalRows ∧ children a.batches ≤ limits.totalChildren ∧
      children a.batches = 2 * File.runCount a.batches := by
  obtain ⟨_, _, _, blocks, cap⟩ := h
  rw [height]
  exact ⟨cap.1, cap.2, File.children_eq blocks⟩

public theorem tighten_iff (h : Admitted limits input a) {n c : Nat}
    (rows : n ≤ limits.totalRows) (cells : c ≤ limits.totalChildren) :
    Admitted { limits with totalRows := n, totalChildren := c } input b ↔
      b = a ∧ (observe a).rowCount ≤ n ∧ 2 * File.runCount a.batches ≤ c := by
  constructor
  · intro smaller
    obtain ⟨ix, idx, field, blocks, cap⟩ := smaller
    have original : Admitted limits input b :=
      ⟨ix, idx, field, blocks, cap.1.trans rows, cap.2.trans cells⟩
    have same : b = a := Except.ok.inj ((native original).1.symm.trans (native h).1)
    subst b
    rw [height, ← File.children_eq blocks]
    exact ⟨rfl, cap⟩
  · rintro ⟨rfl, heightCap, runCap⟩
    obtain ⟨ix, idx, field, blocks, _⟩ := h
    rw [height] at heightCap
    rw [← File.children_eq blocks] at runCap
    exact ⟨ix, idx, field, blocks, heightCap, runCap⟩

public theorem physical (w : File.IndexAt limits.ipc input ix) (h : Admitted limits input a)
    {i size : Nat} {block : FileBlock} (pos : ix.blocks[i]? = some block) {l : Layout}
    (fr : FrameAt limits input block.offset size block.bodyLength l) (sz : 8 + size = block.metadataLength) :
    let body := input.slice (block.offset + block.metadataLength) block.bodyLength
    ∃ x, a.batches[i]? = some x ∧ x.field = a.field ∧
      x.decoded.rows.length = l.parent.length ∧ x.childCount = 2 * x.decoded.runs.length ∧
      l.ends.length = x.decoded.runs.length ∧ l.values.length = x.decoded.runs.length ∧
      4 * x.decoded.runs.length ≤ (Silmaril.Formats.Arrow.Body.sliceBuffer body l.endData).len ∧
      4 * x.decoded.runs.length ≤ (Silmaril.Formats.Arrow.Body.sliceBuffer body l.valueData).len ∧
      RowsAt l body x.decoded := by
  obtain ⟨field, rs, _⟩ := (File.whole_iff w a).mp (native h).1
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp pos
  have hj := hi.trans_eq rs.length_eq
  have visited := rs.get hi hj
  obtain ⟨count, cost, rows⟩ := File.BlockAt.payload visited fr sz
  obtain ⟨_, _, _, ends, values, twice, endBytes, valueBytes⟩ := spans rows
  exact ⟨a.batches[i], List.getElem?_eq_getElem hj, visited.1.trans field.symm, count, cost.trans twice,
    ends, values, endBytes, valueBytes, rows⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.RunEndInt32
