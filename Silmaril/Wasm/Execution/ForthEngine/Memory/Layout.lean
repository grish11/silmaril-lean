module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Memory.Layout

/-! # Alignment, capacity and memory32 lowering -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

variable {pages : Nat} {loc other : Loc} {i : Cell}

theorem aligned (loc : Loc) : loc.address % 4 = 0 := Proofs.aligned loc

theorem address_injective (h : loc.address = other.address) : loc = other := Proofs.injective h

theorem disjoint (h : loc ≠ other) :
    loc.address + 4 ≤ other.address ∨ other.address + 4 ≤ loc.address := Proofs.separated h

theorem header_fits (h : Header) (hp : 1 ≤ pages) : (Loc.hdr h).fits pages := by
  have := Proofs.header_le h
  change h.offset + 4 ≤ pages * 65536
  omega

/-- All four lanes of a slot cross a page boundary together. -/
theorem slot_fits (l : Lane) (i : Cell) (pages : Nat) :
    (Loc.slot l i).fits pages ↔ pagesFor (i.toNat + 1) ≤ pages := by
  have := Proofs.lane_le l
  simp only [Loc.fits, Loc.address, pagesFor]
  omega

theorem fits_mono (hf : loc.fits pages) {n : Nat} (hp : pages ≤ n) : loc.fits n := by
  exact Nat.le_trans hf (Nat.mul_le_mul_right _ hp)

theorem fits_max (l : Lane) (i : Cell) : (Loc.slot l i).fits 65536 ↔ i < maxSlots := by
  rw [slot_fits]
  change (i.toNat + 1) / 4096 + 1 ≤ 65536 ↔ i.toNat < 268435455
  omega

/-- The last byte may be at 2³² − 1. The exclusive end may be 2³². -/
theorem last_byte_lt (hf : loc.fits pages) (hp : pages ≤ 65536) :
    loc.address + 3 < 2 ^ 32 := by
  unfold Loc.fits at hf
  omega

theorem address_toNat (hf : loc.fits pages) (hp : pages ≤ 65536) :
    (BitVec.ofNat 32 loc.address).toNat = loc.address := by
  have := last_byte_lt hf hp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Shift the slot index by four and use a static offset for the header and lane. -/
theorem slot_shift (l : Lane) (h : i < maxSlots) :
    (i <<< 4).toNat + (16 + l.offset) = (Loc.slot l i).address := Proofs.shift i l h

theorem pagesFor_le (count : Nat) : pagesFor count ≤ 65536 ↔ count ≤ maxSlots.toNat := by
  change count / 4096 + 1 ≤ 65536 ↔ count ≤ 268435455
  omega

end Silmaril.Wasm.Execution.ForthEngine.Memory
