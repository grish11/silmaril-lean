module

public import Silmaril.Prelude.TypeFamily.Geometry
import Silmaril.Prelude.CLayout.Thms

/-! # Placement guarantees for family unions -/

public section
namespace Silmaril.TypeFamily

/-- The same geometry as a C declaration, including nested arms. -/
theorem union_eq_record {Id P : Type} {n : Nat} (abi : P) [ABI.Aligned abi Id]
    (arms : Fin n → CLayout.Ty Id) (packed : Bool) :
    union (fun i => (arms i).field abi) packed =
      (CLayout.Record.mk .union packed arms).layout abi := rfl

variable {n : Nat} (fields : Fin n → Layout) (packed : Bool) (k : Fin n)

@[simp] theorem union_member :
    (union fields packed).member k = CLayout.effective packed (fields k) :=
  CLayout.aggregate_member .union packed fields k

@[simp] theorem union_offset : (union fields packed).offset k = 0 :=
  (union fields packed).union_offset k rfl

theorem union_fits : (fields k).size ≤ (union fields packed).size := by
  have h := (union fields packed).bound k
  cases packed <;> simpa [CLayout.effective, OffsetSet.Placement.Field.packed] using h

end Silmaril.TypeFamily
