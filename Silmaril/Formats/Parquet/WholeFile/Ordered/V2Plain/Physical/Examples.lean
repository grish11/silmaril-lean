module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open RecursiveSchema
open FlatColumn.Expanded.OrderedInt32.Examples (optionalFrame optionalFrames)

def physicalCaps : Tree.Physical.Limits :=
  { rows := { chunk := { maxChunkBytes := 27, maxBodyBytes := 6, levels := ⟨2, 2⟩, maxRows := 2, maxSlots := 2 } }
    values := ⟨6, 0⟩ }

def primitive (b : Bool) : Tree.LeafPlan Tree.Physical.Kind :=
  let path := if b then "b" else "y"
  ⟨b.toNat, ⟨⟨⟨b.toNat + 1, [path]⟩, path, true⟩, if b then .byteArray else .mixed (.signed .int32), []⟩⟩

private theorem bounds {s : Snapshot.Checked} (bytes : s.bytes = source) (footer : s.footer = ⟨58, 146⟩)
    (b : Bool) : Physical.ColumnBounds limits physicalCaps s group b.toNat := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro c span fs atCol extent framed
  have index : group.columns[b.toNat]? = some (chunk b) := by cases b <;> rfl
  cases Option.some.inj (atCol.symm.trans index)
  let start := if b then 31 else 4
  have pos : Page.columnSpan s.footer.start (chunk b).metadata = some ⟨start, start + 27⟩ := by
    rw [footer]
    cases b <;> decide +kernel
  cases Option.some.inj (extent.symm.trans pos)
  rw [bytes] at framed
  have one := optionalFrames (source := source) start (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
  rw [framed.unique one]
  refine ⟨by simp [chunk], rfl, by simp [physicalCaps], Nat.le_refl _, Nat.le_refl _, ?_⟩
  intro f mem
  cases List.mem_singleton.mp mem
  refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
  intro i eq
  cases Page.Kind.dataV2.inj eq
  exact Nat.le_refl _

/-- Read both physical carriers from the unchanged strict snapshot,
with a zero per-value cap. Binding data is supplied explicitly. -/
theorem mixed_physical :
    ∃ s, Snapshot.check (Failure := Unit) limits.snapshot source = .ok s ∧
      ∃ b : Tree.Physical.Carrier s 2 0 1 (primitive true),
      ∃ y : Tree.Physical.Carrier s 2 0 0 (primitive false),
      ∃ bs ys, b.read physicalCaps = .ok bs ∧ y.read physicalCaps = .ok ys ∧
        Tree.Physical.Rows.originalAtoms b bs = [⟨0, 0, none⟩, ⟨0, 1, some (.byteArray Bytes.empty)⟩] ∧
        Tree.Physical.Rows.originalAtoms y ys = [⟨0, 1, some (.mixed (.signed (.int32 5)))⟩, ⟨0, 0, none⟩] := by
  obtain ⟨s, checked, bytes, footer, metadataEq⟩ := mixed_snapshot
  have atGroup : s.groupAt 0 = some group := by rw [(Snapshot.check_groups checked).2, metadataEq]; rfl
  have wire : Group limits s.bytes s.footer.start schema group columns := by rw [bytes, footer]; exact groupPages
  let b : Tree.Physical.Carrier s 2 0 1 (primitive true) :=
    .byteArray rfl ⟨group, chunk true, ⟨31, 58⟩, atGroup, rfl, rfl, rfl, rfl,
      by decide, ⟨rfl, rfl⟩, by decide, by decide, by rw [footer]; decide +kernel⟩
  let plan := Tree.Mixed.signedPlan (Tree.Physical.mixedPlan (primitive false) (.signed .int32)) .int32
  let binding : Tree.SignedBinding s 2 0 0 :=
    ⟨plan, plan.path.shape, group, chunk false, ⟨4, 31⟩, rfl, atGroup, rfl, rfl, rfl, rfl,
      .uncompressed, rfl, .plain (by decide) rfl, rfl, by decide, by decide, by rw [footer]; decide +kernel⟩
  let y : Tree.Physical.Carrier s 2 0 0 (primitive false) :=
    .mixed (kind := .signed .int32) rfl (.signed (kind := .int32) rfl binding rfl)
  obtain ⟨bs, rb, ab⟩ := Physical.read_column (s := schema) ⟨1, by decide⟩ b rfl
    ⟨rfl, rfl, rfl, rfl⟩ atGroup wire (bounds bytes footer true)
  obtain ⟨ys, ry, ay⟩ := Physical.read_column (s := schema) ⟨0, by decide⟩ y rfl
    ⟨rfl, rfl, rfl, rfl⟩ atGroup wire (bounds bytes footer false)
  exact ⟨s, checked, b, y, bs, ys, rb, ry, ab, ay⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
