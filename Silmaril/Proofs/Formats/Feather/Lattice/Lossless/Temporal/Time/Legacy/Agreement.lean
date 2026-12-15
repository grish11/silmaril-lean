module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy.Columns
import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Thms
import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Formats.Feather.V1.Physical.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy

open Silmaril.Formats.Feather
open Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
open V1.Physical (PhysicalColumn)
open V2.Temporal.Time.Mixed (Field Raw)
open V2.Temporal.Time.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)

variable {input : KBytes} {framing : V1.LegacyFraming input} {table : V1.Table}
  {cells : List V1.Physical.Cells} {cols : List PhysicalColumn} {ps : List (Field × Raw)}

public theorem observed_iff (bind : List.Forall₂ Binds cols ps) (n : Nat) (x : Observation) :
    Observed n cols x ↔ Represents (ps.map Prod.fst) [batch n ps] x := by
  constructor
  · rintro ⟨qs, h, rep⟩
    exact bindings_unique h bind ▸ rep
  · exact fun h => ⟨ps, bind, h⟩

public theorem read_iff (w : V1.Physical.Wire framing table cells cols)
    (bind : List.Forall₂ Binds cols ps) :
    V1.Physical.readFile framing = .ok cols ∧
      ((∃! x, Observed table.numRows cols x) ↔ (batch table.numRows ps).valid) := by
  refine ⟨V1.Physical.readFile_complete w, ?_⟩
  simp_rw [observed_iff bind]
  constructor
  · rintro ⟨_, rep, _⟩
    exact (rep.1 _ (.head _)).2
  · intro valid
    apply representable
    rw [List.forall_mem_singleton]
    exact ⟨shapes bind (Ordered.wire_aligned w), valid⟩

public theorem common_iff {limits : Limits} {data : KBytes} {ix : File.Index} {es : List Dispatch.Entry}
    (w : V1.Physical.Wire framing table cells cols) (bind : List.Forall₂ Binds cols ps)
    (v : Dispatch.FileAt limits data ix es) :
    let fs := ps.map Prod.fst
    let one := batch table.numRows ps
    let many := es.map Dispatch.Entry.batch
    (V1.Physical.readFile framing = .ok cols ∧
      ∃ out x, Dispatch.read limits data = .ok out ∧ Observed table.numRows cols x ∧ Native out x) ↔
      one.valid ∧ Admitted limits data ix es ∧ fs = ix.fields ∧ table.numRows = height many ∧
        flat fs [one] = flat fs many := by
  have count : height [batch table.numRows ps] = table.numRows := by simp [height, batch]
  constructor
  · rintro ⟨_, out, x, read, old, new⟩
    have left := (observed_iff bind _ x).mp old
    have right := ((read_native v read).2.2 x).mp new
    obtain ⟨fields, rows, values⟩ := (same_iff left right).mp rfl
    exact ⟨(left.1 _ (.head _)).2, (Dispatch.whole_accepted_iff v).mp ⟨out, read⟩,
      fields, count.symm.trans rows, values⟩
  · rintro ⟨valid, ok, fields, rows, values⟩
    obtain ⟨read, accepts⟩ := read_iff w bind
    obtain ⟨x, old, _⟩ := accepts.mpr valid
    obtain ⟨out, r, y, new, _⟩ := (admitted_iff v).mpr ok
    have eq := (same_iff ((observed_iff bind _ x).mp old) (((read_native v r).2.2 y).mp new)).mpr
      ⟨fields, count.trans rows, values⟩
    exact ⟨read, out, x, r, old, eq ▸ new⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Legacy
