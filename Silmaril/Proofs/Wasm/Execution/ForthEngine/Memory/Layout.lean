module

public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! # Geometry of the header and interleaved lanes -/

namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs

public theorem header_le (h : Header) : h.offset ≤ 12 := by cases h <;> decide
public theorem lane_le (l : Lane) : l.offset ≤ 12 := by cases l <;> decide

public theorem aligned (loc : Loc) : loc.address % 4 = 0 := by
  cases loc with
  | hdr h => cases h <;> decide
  | slot l i => cases l <;> simp only [Loc.address, Lane.offset] <;> omega

public theorem injective {p q : Loc} (h : p.address = q.address) : p = q := by
  match p, q with
  | .hdr a, .hdr b =>
    cases a <;> cases b <;> simp_all [Loc.address, Header.offset]
  | .hdr a, .slot b j =>
    have := header_le a
    simp only [Loc.address] at h
    omega
  | .slot a i, .hdr b =>
    have := header_le b
    simp only [Loc.address] at h
    omega
  | .slot a i, .slot b j =>
    have := lane_le a
    have := lane_le b
    simp only [Loc.address] at h
    have e : i = j := BitVec.eq_of_toNat_eq (by omega)
    subst j
    cases a <;> cases b <;> simp_all [Lane.offset]

public theorem separated {p q : Loc} (h : p ≠ q) :
    p.address + 4 ≤ q.address ∨ q.address + 4 ≤ p.address := by
  have := aligned p
  have := aligned q
  have : p.address ≠ q.address := fun eq => h (injective eq)
  omega

public theorem shift (i : Cell) (l : Lane) (h : i < maxSlots) :
    (i <<< 4).toNat + (16 + l.offset) = (Loc.slot l i).address := by
  change i.toNat < 268435455 at h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [Loc.address]
  omega

end Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs
