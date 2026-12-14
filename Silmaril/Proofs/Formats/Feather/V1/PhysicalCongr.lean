module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
public import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.Physical
import Silmaril.Proofs.Formats.Feather.V1.PhysicalColumnCongr
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.PhysicalCongr

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical

section
variable {input input' : KBytes}
variable (inputWf : input.wf = true) (input'Wf : input'.wf = true)
variable (content : input ≈ input')

include inputWf input'Wf content

/-- A mixed physical whole-file witness transports across well-formed,
content-equivalent `KBytes` by re-framing the target input at the same metadata
window, preserving the same table, tagged cells and physical observation. -/
theorem wire_congr_of_equiv {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Physical.Wire framing table cells observation) :
    Physical.Wire (Metadata.LegacyFraming.congr_of_equiv inputWf input'Wf content framing)
      table cells observation := by
  let framing' : LegacyFraming input' :=
    Metadata.LegacyFraming.congr_of_equiv inputWf input'Wf content framing
  change Physical.Wire framing' table cells observation
  have hslice : framing.metadataStart + framing.metadataLength ≤ input.len := by
    have := framing.metadataBounds
    omega
  have hstart : framing.metadataStart ≤ input.len := by
    have := framing.metadataBounds
    omega
  have hmeta : framing.metadataBytes ≈ framing'.metadataBytes := by
    calc
      framing.metadataBytes ≈ input.slice framing.metadataStart framing.metadataLength := by
        rw [KBytes.equiv_iff, framing.metadataExact,
          KBytes.toList_slice input framing.metadataStart framing.metadataLength inputWf hslice]
      _ ≈ input'.slice framing.metadataStart framing.metadataLength :=
        KBytes.slice_congr inputWf input'Wf content hslice
      _ ≈ framing'.metadataBytes := by
        rw [Metadata.LegacyFraming.congr_of_equiv_metadataBytes inputWf input'Wf content framing]
  have metadata' : Category.MetadataAt framing' table (cells.map Cells.kind) := by
    have read : Category.readMetadata framing = .ok (table, cells.map Cells.kind) :=
      Category.readMetadata_complete wire.metadata
    have read' : Category.readMetadata framing' = .ok (table, cells.map Cells.kind) := by
      calc
        Category.readMetadata framing' = Category.readMetadata framing := by
          symm
          exact Category.readMetadata_content framing framing' hmeta
        _ = .ok (table, cells.map Cells.kind) := read
    exact Category.readMetadata_sound read'
  refine ⟨metadata', ?_, ?_, wire.observed⟩
  · calc
      input'.read 4 4 = input.read 4 4 := by
        symm
        exact Proofs.Formats.Feather.V1.Physical.headerPadding_congr_of_equiv
          (framing := framing) (framing' := framing') content
      _ = 0 := wire.headerPadding
  · rw [Metadata.LegacyFraming.congr_of_equiv_metadataStart inputWf input'Wf content framing]
    exact Proofs.Formats.Feather.V1.PhysicalColumnCongr.columnsWire_congr_of_equiv
      inputWf input'Wf content hstart wire.layout

end

end Silmaril.Proofs.Formats.Feather.V1.PhysicalCongr
