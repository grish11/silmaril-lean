module

public import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms

public section

namespace Silmaril.Formats.ThriftCompact.Wire.CollectionExamples

/-- The first extended count has a one-byte canonical length. -/
theorem extended :
    readCollectionHeader .canonical 15 (.ofList [0xfc, 15, 0]) 0 = .ok (⟨15, .struct⟩, 2) := by
  have h : CollectionHeaderWire .canonical .struct [0xfc, 15] 15 :=
    .long rfl rfl (.last 15 (by decide)) (by decide) (by decide)
  exact readCollectionHeader_wire (suffix := [0]) h (by decide) (by decide +kernel)

/-- A redundant high zero consumes another byte and needs permissive mode.
Neither mode may ignore the collection size limit. -/
theorem redundant :
    let bytes := Bytes.ofList [0xfc, 0x8f, 0, 0]
    readCollectionHeader .permissive 15 bytes 0 = .ok (⟨15, .struct⟩, 3) ∧
    readCollectionHeader .canonical 15 bytes 0 = .error .noncanonicalVarint ∧
    readCollectionHeader .permissive 14 bytes 0 = .error .lengthLimit := by
  have h : CollectionHeaderWire .permissive .struct [0xfc, 0x8f, 0] 15 :=
    .long rfl rfl (.more 0x8f (by decide) (.last 0 (by decide)) (by decide)) (by decide) (by decide)
  exact ⟨readCollectionHeader_wire (suffix := [0]) h (by decide) (by decide +kernel),
    rfl, rfl⟩

end Silmaril.Formats.ThriftCompact.Wire.CollectionExamples
