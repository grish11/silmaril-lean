module

public import Silmaril.Prelude.OffsetSet.Map.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Map.Graphs

/-! Executable equivalences with the right-unique subfamilies of finite offset sets. -/

@[expose] public section

namespace Silmaril.OffsetSet

@[simp] theorem mem_offsets_partialMap (f : PartialMap) (s : Span) :
    s ∈ offsets f ↔ f.lookup s.start = some s.length :=
  Proofs.Prelude.OffsetSet.Map.mem_partial f s

@[simp] theorem mem_offsets_finsupp (f : Nat →₀ Nat) (s : Span) :
    s ∈ offsets f ↔ f s.start = s.length ∧ 0 < s.length :=
  Proofs.Prelude.OffsetSet.Map.mem_support f s

instance (f : PartialMap) : RightUnique f where
  unique := by
    rintro ⟨i, n⟩ ⟨j, m⟩
    simp only [mem_offsets_partialMap]
    grind

instance (f : Nat →₀ Nat) : RightUnique f where
  unique := by
    rintro ⟨i, n⟩ ⟨j, m⟩
    simp only [mem_offsets_finsupp]
    grind

instance (f : Nat →₀ Nat) : Positive f :=
  ⟨fun s hs => ((mem_offsets_finsupp f s).mp hs).2⟩

instance (x : Functional) : RightUnique x := x.property.congr rfl
instance (x : PositiveFunctional) : RightUnique x := x.property.1.congr rfl
instance (x : PositiveFunctional) : Positive x := x.property.2.congr rfl

theorem partialMap_ext {f g : PartialMap} (h : offsets f = offsets g) : f = g :=
  Proofs.Prelude.OffsetSet.Map.partial_ext h

theorem finsupp_ext {f g : Nat →₀ Nat} (h : offsets f = offsets g) : f = g :=
  Proofs.Prelude.OffsetSet.Map.finsupp_ext h

theorem lookup_ofSpans (xs : List Span) (h : RightUnique xs) (s : Span) :
    (partialMapOfSpans xs).lookup s.start = some s.length ↔ s ∈ xs :=
  Proofs.Prelude.OffsetSet.Map.lookup_ofSpans xs h s

theorem offsets_partialMapOfSpans (x : Sorted) (h : RightUnique x) :
    offsets (partialMapOfSpans x.spans) = offsets x :=
  Set.ext fun s => (mem_offsets_partialMap _ s).trans (lookup_ofSpans _ (h.congr rfl) s)

theorem mem_offsets_toFinsupp (f : PartialMap) (s : Span) :
    s ∈ offsets f.toFinsupp ↔ s ∈ offsets f ∧ 0 < s.length := by
  rw [mem_offsets_finsupp, mem_offsets_partialMap]
  change (f.lookup s.start).getD 0 = _ ∧ _ ↔ _
  cases f.lookup s.start <;> simp; omega

theorem offsets_toFinsupp (f : PartialMap) (h : Positive f) :
    offsets f.toFinsupp = offsets f :=
  Set.ext fun s => (mem_offsets_toFinsupp f s).trans ⟨And.left, fun hs => ⟨hs, h.pos s hs⟩⟩

/-- All finite partial maps, including bindings to zero. -/
def partialMapEquiv : PartialMap ≃ Functional where
  toFun f := ⟨toSorted f, RightUnique.congr inferInstance (offsets_toSorted f).symm⟩
  invFun x := partialMapOfSpans x.val.spans
  left_inv f := partialMap_ext ((offsets_partialMapOfSpans (toSorted f)
    (RightUnique.congr inferInstance (offsets_toSorted f).symm)).trans (offsets_toSorted f))
  right_inv x := Subtype.ext (Sorted.ext ((offsets_toSorted _).trans
    (offsets_partialMapOfSpans x.val x.property)))

/-- Read missing starts as zero. Positivity ensures that no member disappears. -/
def PositiveFunctional.toFinsupp (x : PositiveFunctional) : Nat →₀ Nat :=
  (partialMapOfSpans x.val.spans).toFinsupp

theorem PositiveFunctional.offsets_toFinsupp (x : PositiveFunctional) :
    offsets x.toFinsupp = offsets x.val := by
  have e := offsets_partialMapOfSpans x.val x.property.1
  exact (OffsetSet.offsets_toFinsupp _ (x.property.2.congr e.symm)).trans e

/-- Natural-valued finitely supported functions correspond exactly to positive graphs. -/
def finsuppEquiv : (Nat →₀ Nat) ≃ PositiveFunctional where
  toFun f := ⟨toSorted f, RightUnique.congr inferInstance (offsets_toSorted f).symm,
    Positive.congr inferInstance (offsets_toSorted f).symm⟩
  invFun := PositiveFunctional.toFinsupp
  left_inv f := finsupp_ext ((PositiveFunctional.offsets_toFinsupp _).trans (offsets_toSorted f))
  right_inv x := Subtype.ext (Sorted.ext ((offsets_toSorted _).trans x.offsets_toFinsupp))

@[simp] theorem offsets_partialMapEquiv (f : PartialMap) :
    offsets (partialMapEquiv f) = offsets f := offsets_toSorted f

@[simp] theorem offsets_finsuppEquiv (f : Nat →₀ Nat) :
    offsets (finsuppEquiv f) = offsets f := offsets_toSorted f

end Silmaril.OffsetSet
