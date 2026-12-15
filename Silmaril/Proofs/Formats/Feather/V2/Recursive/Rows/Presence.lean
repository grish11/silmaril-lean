module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows

open Silmaril.Formats
open Arrow (FieldNode Buffer)
open Arrow.Body (sliceBuffer validAt)
open Arrow.RecursiveSchema.Batch.Semantics
open Feather.V2.Recursive.Rows

variable {body : KBytes} {n : FieldNode} {b : Buffer} {nullable : Bool}
  {vis : Array Bool} {p : Presence}

private theorem required_iff : requiredNull nullable p = none ↔ Required nullable p := by
  cases nullable
  · simp only [requiredNull, Bool.false_eq_true, ite_false, List.find?_eq_none, List.mem_range,
      Required, true_implies]
    constructor
    · intro h i hi visible
      specialize h i hi
      rw [visible, Array.getElem?_eq_getElem hi] at h
      rw [Array.getElem?_eq_getElem hi]
      cases bit : p.valid[i] <;> simp_all
    · intro h i hi bad
      have visible : p.visible[i]? = some true := by
        cases eq : p.visible[i]? with
        | none => simp [eq] at bad
        | some v => cases v <;> simp_all
      simp [h i hi visible] at bad
  · simp [requiredNull, Required]

private theorem bitmap {s : KBytes} {count : Nat} {xs : List Bool} :
    Bits s count xs ↔ List.Forall₂ (fun i v => validAt s i = some v) (List.range count) xs := by
  unfold Bits validAt
  by_cases empty : s.len = 0 <;> simp [empty, eq_comm]

public theorem presence_iff :
    PresenceWire body n b nullable vis p ↔
      p.visible = vis ∧ vis.size = n.length ∧ Bits (sliceBuffer body b) n.length p.valid.toList ∧
      p.valid.toList.countP (!·) = n.nullCount ∧ Required nullable p := by
  constructor
  · intro h
    exact ⟨h.fromAncestors, h.visibilityLength, bitmap.mpr h.fromBitmap, h.nullCount, required_iff.mp h.required⟩
  · rintro ⟨a, v, bits, count, req⟩
    exact ⟨a, v, bitmap.mp bits, count, required_iff.mpr req⟩

public theorem presence_result (i : Nat) (sz : vis.size = n.length)
    {xs : List Bool} (hb : Bits (sliceBuffer body b) n.length xs) :
    readPresence body i n b nullable vis =
      if xs.countP (!·) ≠ n.nullCount then .error (.nullCount i n.nullCount (xs.countP (!·)))
      else match requiredNull nullable ⟨vis, xs.toArray⟩ with
        | some j => .error (.requiredNull i j)
        | none => .ok ⟨vis, xs.toArray⟩ := by
  have read : ((List.range n.length).mapM fun j =>
      match validAt (sliceBuffer body b) j with
      | some bit => Except.ok bit
      | none => Except.error (Error.bitmap i j)) = .ok xs :=
    List.mapM_eq_ok_iff_forall₂.mpr ((bitmap.mp hb).imp fun j bit eq => by simp [eq])
  simp only [readPresence, sz, ne_eq, not_true_eq_false, ite_false]
  erw [read]
  rfl

public theorem presence_eq (i : Nat) (h : PresenceWire body n b nullable vis p) :
    readPresence body i n b nullable vis = .ok p := by
  obtain ⟨a, sz, bits, count, _⟩ := presence_iff.mp h
  rw [presence_result i sz bits, ite_eq_right (not_not.mpr count)]
  have eq : (⟨vis, p.valid.toList.toArray⟩ : Presence) = p := by simp [← a]
  rw [eq, h.required]

public theorem struct_visible (i : Nat) :
    (childVisibility p .struct)[i]? = some true ↔
      p.visible[i]? = some true ∧ p.valid[i]? = some true := by
  simp [childVisibility, Presence.present, Array.getElem?_zipWith_eq_some]

public theorem list_visible {xs : Array Nat} {i j : Nat}
    (initial : xs[0]?.getD 0 = 0)
    (ordered : ∀ t < p.present.size, xs[t]?.getD 0 ≤ xs[t + 1]?.getD 0)
    (parent : i < p.present.size) (lo : xs[i]?.getD 0 ≤ j) (hi : j < xs[i + 1]?.getD 0) :
    (childVisibility p (.list xs))[j]? = some true ↔
      p.visible[i]? = some true ∧ p.valid[i]? = some true := by
  change (listVisibility p.present xs)[j]? = some true ↔ _
  rw [listVisibility_window initial ordered parent lo hi]
  exact struct_visible i

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Rows
