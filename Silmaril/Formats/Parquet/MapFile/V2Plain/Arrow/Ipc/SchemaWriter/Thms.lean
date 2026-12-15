module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Bytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Schema
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Frame

/-! Numeric sufficiency for canonical Map metadata. An arbitrary suffix
has no interpretation here. An EOS suffix yields a complete typed stream. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter

open Arrow.StreamWriter (Window)
open Feather.V2

variable {l : Caps} {n trailing : Nat} {name : String} {tail : KBytes}

theorem numeric (n : Nat) :
    317 + n ≤ size n ∧ size n < 317 + n + 8 ∧ size n % 8 = 0 ∧
      (size n < 2^31 ↔ n ≤ 2^31 - 8 - 317) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.numeric n

theorem extent (name : String) :
    (metadata name).wf = true ∧ (metadata name).len = size name.utf8ByteSize :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.extent name

theorem check_iff : check l n trailing = .ok () ↔ Fits l n trailing :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.check_iff

theorem too_wide (over : 2^31 - 8 - 317 < n) : check l n trailing = .error .width := by
  have := (numeric n).2.2.2
  simp [check, show n ≠ 0 by omega, show 2^31 ≤ size n by omega]

theorem prepend_iff {output : KBytes} :
    prepend l name tail = .ok output ↔
      Fits l name.utf8ByteSize tail.len ∧ tail.wf = true ∧ output = frame name tail :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.prepend_iff

/-- Any well-formed carrier of the emitted metadata octets has the
independent V5 Message, Map and signed child witnesses. -/
theorem schema {s : KBytes} (ok : Fits l name.utf8ByteSize trailing)
    (wf : s.wf = true) (bytes : s.toList = (metadata name).toList) :
    MapInt32.SchemaBytes l.record.ipc s (field name) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.schema ok wf bytes

theorem suffix (name : String) (tail : KBytes) :
    Window tail (frame name tail) (cursor name) ∧
      (frame name tail).len = cursor name + tail.len ∧
      (frame name tail).toList.drop (cursor name) = tail.toList :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.suffix name tail

theorem header (ok : Fits l name.utf8ByteSize tail.len) (wf : tail.wf = true) :
    Header l (frame name tail) name (size name.utf8ByteSize) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.header ok wf

theorem prepend_read (ok : Fits l name.utf8ByteSize tail.len) (wf : tail.wf = true) :
    prepend l name tail = .ok (frame name tail) ∧ start l (frame name tail) = .ok (name, cursor name) :=
  ⟨prepend_iff.mpr ⟨ok, wf, rfl⟩, (Ipc.header (header ok wf)).1⟩

/-- Only an explicit EOS continuation is certified here as a whole stream. -/
theorem schema_only (ok : Fits l name.utf8ByteSize 8) :
    Wire l (frame name Arrow.StreamWriter.eos) name (size name.utf8ByteSize) (cursor name) [] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter.schema_only ok

theorem readback (ok : Fits l name.utf8ByteSize 8) :
    emptyStream l name = .ok (frame name Arrow.StreamWriter.eos) ∧
      Ipc.read l (frame name Arrow.StreamWriter.eos) = .ok ⟨name, [], by decide⟩ ∧
      ToArrow.Exact (Logical.events ⟨name, [], by decide⟩) name [] (by decide) :=
  ⟨prepend_iff.mpr ⟨ok, rfl, rfl⟩, Ipc.admitted (schema_only ok) (by decide)⟩

/-- A file with no row groups requires no record emission. An empty
group still requires its own record and is outside this result. -/
theorem no_groups {caps : V2Plain.Limits} {r : Root} (f : File caps r)
    (bound : f.toOrigin.admitted) (absent : f.parts = [])
    (ok : Fits l f.names.outer.utf8ByteSize 8) :
    emptyStream l f.names.outer = .ok (frame f.names.outer Arrow.StreamWriter.eos) ∧
      (Ipc.read l (frame f.names.outer Arrow.StreamWriter.eos)).map Logical.events =
        .ok (ToArrow.read r caps f.bytes) :=
  ⟨(readback ok).1, Ipc.agreement (schema_only ok) f bound rfl absent.symm (by rw [absent]; decide)⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
