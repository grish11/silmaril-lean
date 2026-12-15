module

public import Silmaril.Prelude.TypeFamily.Defs
public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.CLayout.Thms

/-! # Layouts of decoded types and of finite payload unions -/

@[expose] public section
namespace Silmaril.TypeFamily

universe u i a
variable {ι : Type i} {A : Type a} (F : TypeFamily.{u+1} ι)

/-- Flatten typeclass evidence into a table. No byte interpretation is required. -/
def layouts [∀ k, HasLayout (F.El k)] (k : ι) : Layout := layoutOf (F.El k)

def layoutsIn (abi : A) [∀ k, HasLayoutIn abi (F.El k)] (k : ι) : Layout :=
  layoutIn abi (F.El k)

def geometry [∀ k, LayoutLike (F.El k)] (k : ι) : F.El k → Layout := LayoutLike.layout

/-- A bare union. The index is external and takes no storage. -/
def union {n : Nat} (fields : Fin n → Layout) (packed := false) : CLayout.Layout n :=
  CLayout.aggregate .union packed fields

/-- Select and order any finite list of alternatives from an arbitrary vocabulary. -/
def unionOf (fields : ι → Layout) (xs : List ι) (packed := false) : CLayout.Layout xs.length :=
  union (fields ∘ xs.get) packed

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
