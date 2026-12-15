module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Fixture

open Silmaril.Formats.Arrow hiding Column
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record

public theorem two_fields (cs : List Column) (n size : Nat) (rows : n ≤ 2) (bytes : size ≤ 40)
    (count : cs.length = 2)
    (shape : ∀ c ∈ cs, c.Shape n) (body : bodyExtent n cs = size) :
    let l : Limits := {fields := 2, rows := 2, metadataBytes := 200, bodyBytes := size}
    emitRecord l (cs.map Column.field) n cs = .ok (canonical n cs) ∧
      readRecord l (cs.map Column.field) (canonical n cs) 0 = .ok ⟨n, cs, 208 + size⟩ := by
  let l : Limits := {fields := 2, rows := 2, metadataBytes := 200, bodyBytes := size}
  have caps : Bounds l n cs.length (bodyExtent n cs) := by
    rw [count, body]
    exact ⟨rows, by omega, Nat.le_refl _, Nat.le_refl _, by decide, Nat.le_refl _, by omega⟩
  obtain ⟨wf, len, _⟩ := canonical_extent shape caps
  have read := read_record_at shape caps wf rfl .self
  rw [len, count, body, Nat.zero_add] at read
  exact ⟨emit_record_iff.mpr ⟨rfl, shape, caps, rfl⟩, read⟩

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record.Fixture
