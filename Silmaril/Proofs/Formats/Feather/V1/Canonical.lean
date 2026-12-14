module

public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Canonical

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Canonical

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem zeroPadded_sound {input : KBytes} {buffer : Nat × Nat}
    (checked : zeroPadded input buffer = true) : ZeroPadded input buffer := by
  intro index low high
  simp only [zeroPadded, List.all_eq_true, List.mem_range, beq_iff_eq] at checked
  have := checked (index - buffer.2) (by omega)
  rwa [show buffer.1 + buffer.2 + (index - buffer.2) = buffer.1 + index by omega] at this

theorem checkPadding_sound {input : KBytes} :
    ∀ {buffers : List (Nat × Nat)} {u : Unit}, checkPadding input buffers = .ok u →
      ∀ buffer ∈ buffers, ZeroPadded input buffer
  | [], _, _ => by simp
  | buffer :: buffers, u, checked => by
    simp only [checkPadding] at checked
    split at checked
    · rename_i padded
      intro other member
      rcases List.mem_cons.mp member with rfl | rest
      · exact zeroPadded_sound padded
      · exact checkPadding_sound checked other rest
    · cases checked

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List Physical.PhysicalColumn}
    (read : Canonical.readFile framing = .ok observation) :
    ∃ table cells, Canonical.Wire framing table cells observation := by
  simp only [Canonical.readFile, bindOk, mapError_ok] at read
  obtain ⟨⟨table, kinds⟩, hMeta, u, hHeader, cells, hCells, u', hPadding, hResult⟩ := read
  have header : input.read 4 4 = 0 := by
    unfold Canonical.ensure at hHeader; split at hHeader <;> simp_all
  simp only [pure, Except.pure, Except.ok.injEq] at hResult
  subst hResult
  obtain ⟨layout, hKinds⟩ := Physical.checkColumns_sound hCells
  refine ⟨table, cells, ⟨?_, header, layout, rfl⟩, ?_⟩
  · rw [hKinds]; exact Category.readMetadata_sound hMeta
  · rw [hKinds]; exact checkPadding_sound hPadding

theorem zeroPadded_complete {input : KBytes} {buffer : Nat × Nat}
    (padded : ZeroPadded input buffer) : zeroPadded input buffer = true := by
  simp only [zeroPadded, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro k hk
  have := padded (buffer.2 + k) (by omega) (by omega)
  rwa [show buffer.1 + (buffer.2 + k) = buffer.1 + buffer.2 + k by omega] at this

/-- Every canonical witness passes the padding check on the reader's metadata:
the metadata reader is complete, so it returns this witness's table. -/
theorem paddingChecked_of_wire {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Canonical.Wire framing table cells observation) : paddingChecked framing = true := by
  unfold paddingChecked
  rw [Category.readMetadata_complete wire.physical.metadata]
  simp only [List.all_eq_true]
  intro buffer member
  exact zeroPadded_complete (wire.padding buffer member)

private theorem checkPadding_complete {input : KBytes} {buffers : List (Nat × Nat)}
    (padded : ∀ buffer ∈ buffers, ZeroPadded input buffer) :
    checkPadding input buffers = .ok () := by
  induction buffers with
  | nil => rfl
  | cons first rest ih =>
    rw [checkPadding, zeroPadded_complete (padded first (by simp))]
    exact ih fun buffer member => padded buffer (.tail first member)

theorem readFile_complete {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Canonical.Wire framing table cells observation) :
    Canonical.readFile framing = .ok observation := by
  have read := Physical.readFile_complete wire.physical
  have metadata := Category.readMetadata_complete wire.physical.metadata
  simp only [Physical.readFile, metadata, Except.mapError, Physical.ensure, wire.physical.headerPadding,
    ↓reduceIte, bind, Except.bind, pure, Except.pure] at read
  cases checked : Physical.checkColumns input framing.metadataStart table.numRows 0 Int32.dataStart
      table.columns (cells.map Physical.Cells.kind) with
  | error e => simp [checked] at read
  | ok results =>
    rw [checked] at read
    simp only [Canonical.readFile, metadata, Except.mapError, Canonical.ensure, wire.physical.headerPadding,
      ↓reduceIte, bind, Except.bind, checked, checkPadding_complete wire.padding, pure, Except.pure]
    exact congrArg Except.ok (Except.ok.inj read)

theorem readFile_of_physical_iff {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Physical.Wire framing table cells observation) :
    Canonical.readFile framing = .ok observation ↔
      ∀ buffer ∈ fileBuffers input Int32.dataStart table.columns (cells.map Physical.Cells.kind),
        ZeroPadded input buffer := by
  constructor
  · intro read
    obtain ⟨_, _, canonical⟩ := readFile_sound read
    obtain ⟨rfl, rfl, _⟩ := wire.unique canonical.physical
    exact canonical.padding
  · exact fun padded => readFile_complete ⟨wire, padded⟩

theorem wire_of_paddingChecked {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Physical.Wire framing table cells observation) (checked : paddingChecked framing = true) :
    Canonical.Wire framing table cells observation := by
  simp only [paddingChecked, Category.readMetadata_complete wire.metadata, List.all_eq_true] at checked
  exact ⟨wire, fun buffer member => zeroPadded_sound (checked buffer member)⟩

end Silmaril.Proofs.Formats.Feather.V1.Canonical
