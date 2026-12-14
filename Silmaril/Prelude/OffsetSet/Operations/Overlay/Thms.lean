module

public import Silmaril.Prelude.OffsetSet.Operations.Overlay.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Operations.Overlay

/-! Set semantics and constructors for disjoint overlays and intersections. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

variable {α β : Type*}

section Sets
variable [HasOffsets α] [HasOffsets β] (x : α) (y : β)

theorem covered_union : covered (union x y) = covered x ∪ covered y := by
  ext i
  change (∃ s, (s ∈ offsets x ∨ s ∈ offsets y) ∧ i ∈ bytes s) ↔ _
  simp [covered, or_and_right, exists_or]

/-- Inclusion can be strict. Distinct rows can own some of the same bytes. -/
theorem covered_inter_subset : covered (inter x y) ⊆ covered x ∩ covered y := by
  rintro i ⟨s, ⟨a, b⟩, h⟩
  exact ⟨⟨s, a, h⟩, ⟨s, b, h⟩⟩

theorem covered_inter_of_compatible (h : Compatible x y) :
    covered (inter x y) = covered x ∩ covered y :=
  Set.Subset.antisymm (covered_inter_subset x y)
    (Proofs.Prelude.OffsetSet.Operations.inter_covers_shared x y h)

theorem covered_geometricInter : covered (geometricInter x y) = covered x ∩ covered y :=
  Proofs.Prelude.OffsetSet.Operations.covered_geometricInter x y

theorem disjoint_union_iff : PairwiseDisjoint (union x y) ↔
    PairwiseDisjoint x ∧ PairwiseDisjoint y ∧ Compatible x y :=
  Proofs.Prelude.OffsetSet.Operations.disjoint_union_iff x y

theorem compatible_of_disjoint (h : Disjoint (covered x) (covered y)) : Compatible x y :=
  fun s hs t ht _ => Set.disjoint_left.mpr fun _ a b =>
    Set.disjoint_left.mp h ⟨s, hs, a⟩ ⟨t, ht, b⟩

theorem disjoint_inter (h : PairwiseDisjoint x) : PairwiseDisjoint (inter x y) :=
  ⟨fun a b => h.unique a.1 b.1⟩

theorem disjoint_geometricInter (a : PairwiseDisjoint x) (b : PairwiseDisjoint y) :
    PairwiseDisjoint (geometricInter x y) :=
  Proofs.Prelude.OffsetSet.Operations.disjoint_geometricInter x y a b

theorem fits_union {lo hi : Nat} (a : Fits x lo hi) (b : Fits y lo hi) :
    Fits (union x y) lo hi :=
  ⟨a.valid, fun s hs => hs.elim (a.within s) (b.within s)⟩

end Sets

section Finite
variable [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β)

@[simp] theorem offsets_unionFinite : offsets (unionFinite x y) = union x y := by
  ext s
  simp [unionFinite, union]

@[simp] theorem offsets_interFinite : offsets (interFinite x y) = inter x y := by
  ext s
  simp [interFinite, inter]

@[simp] theorem offsets_geometricInterFinite :
    offsets (geometricInterFinite x y) = geometricInter x y := by
  ext s
  simp [geometricInterFinite, geometricInter, HasFiniteOffsets.spec, and_comm]

theorem covered_unionFinite : covered (unionFinite x y) = covered x ∪ covered y :=
  (covered_congr (y := union x y) (offsets_unionFinite x y)).trans (covered_union x y)

theorem covered_geometricInterFinite :
    covered (geometricInterFinite x y) = covered x ∩ covered y :=
  (covered_congr (y := geometricInter x y) (offsets_geometricInterFinite x y)).trans
    (covered_geometricInter x y)

theorem unionFinite_comm : unionFinite x y = unionFinite y x :=
  Sorted.ext (by simp [union, Set.union_comm])

theorem unionFinite_assoc {γ : Type*} [HasFiniteOffsets γ] (z : γ) :
    unionFinite (unionFinite x y) z = unionFinite x (unionFinite y z) :=
  Sorted.ext (by simp [union, Set.union_assoc])

theorem interFinite_comm : interFinite x y = interFinite y x :=
  Sorted.ext (by simp [inter, Set.inter_comm])

theorem interFinite_assoc {γ : Type*} [HasFiniteOffsets γ] (z : γ) :
    interFinite (interFinite x y) z = interFinite x (interFinite y z) :=
  Sorted.ext (by simp [inter, Set.inter_assoc])

end Finite

section Disjoint
variable [HasDisjointOffsets α] [HasDisjointOffsets β] (x : α) (y : β)

/-- Deduplication allows equal shared fields. Distinct overlapping rows are rejected. -/
def unionDisjoint (h : Compatible x y) : SortedDisjoint :=
  ⟨unionFinite x y, ((disjoint_union_iff x y).mpr
    ⟨inferInstance, inferInstance, h⟩).congr (offsets_unionFinite x y).symm⟩

@[simp] theorem offsets_unionDisjoint (h : Compatible x y) :
    offsets (unionDisjoint x y h) = union x y := offsets_unionFinite x y

def geometricInterDisjoint : SortedDisjoint :=
  ⟨geometricInterFinite x y, (disjoint_geometricInter x y inferInstance inferInstance).congr
    (offsets_geometricInterFinite x y).symm⟩

@[simp] theorem offsets_geometricInterDisjoint :
    offsets (geometricInterDisjoint x y) = geometricInter x y := offsets_geometricInterFinite x y

end Disjoint

def interDisjoint [HasDisjointOffsets α] [HasFiniteOffsets β] (x : α) (y : β) : SortedDisjoint :=
  ⟨interFinite x y, (disjoint_inter x y inferInstance).congr (offsets_interFinite x y).symm⟩

@[simp] theorem offsets_interDisjoint [HasDisjointOffsets α] [HasFiniteOffsets β] (x : α) (y : β) :
    offsets (interDisjoint x y) = inter x y := offsets_interFinite x y

end Silmaril.OffsetSet.Operations
