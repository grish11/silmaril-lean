module

public import Silmaril.Prelude.OffsetSet.Named.Defs
public import Silmaril.Prelude.OffsetSet.Named.Map.Thms
public import Silmaril.Prelude.OffsetSet.Named.Finset.Thms
import Silmaril.Proofs.Prelude.OffsetSet.Named.Ownership

/-! # Exact membership, certified construction and uniqueness of labelled layouts -/

@[expose] public section

namespace Silmaril.OffsetSet.Named

variable {L H : Type*}

theorem owns_iff (A : Set (Row L)) :
    Owns A ↔ PairwiseDisjoint (erase A) ∧ UniquePositiveLabels A :=
  Proofs.Prelude.OffsetSet.Named.owns_iff A

/-- Erasure is injective on *all* members only when even zero-size
spans have at most one label. Ownership alone imposes no such restriction. -/
theorem injOn_span_iff (A : Set (Row L)) :
    Set.InjOn Prod.snd A ↔ ∀ l k s, (l, s) ∈ A → (k, s) ∈ A → l = k :=
  ⟨fun h _ _ _ a b => congrArg Prod.fst (h a b rfl),
   fun h ⟨l, s⟩ a ⟨k, t⟩ b e => by cases e; exact congrArg (·, s) (h l k s a b)⟩

theorem owns_of_separate (xs : List (Row L)) (h : (xs.map Prod.snd).Pairwise separate) :
    Owns (listRows xs) :=
  Proofs.Prelude.OffsetSet.Named.owns_of_separate xs h

def Disjoint.ofCheck (xs : List (Row L)) (h : checkDisjoint xs = true) : Disjoint L :=
  Disjoint.ofList xs (owns_of_separate xs (of_decide_eq_true h))

theorem mem_offsets [HasRows L H] (x : H) (s : Span) :
    s ∈ offsets x ↔ ∃ l : L, (l, s) ∈ rows x := by rw [← erase_rows]; rfl

/-- Every covered byte has exactly one complete row as its owner. -/
theorem owner [HasDisjointRows L H] (x : H) {i : Nat} (h : i ∈ covered x) :
    ∃! p : Row L, p ∈ rows x ∧ i ∈ bytes p.2 := by
  obtain ⟨s, hs, hi⟩ := h
  obtain ⟨l, hl⟩ := (mem_offsets x s).1 hs
  exact ⟨(l, s), ⟨hl, hi⟩, fun _ hq => HasDisjointRows.owns x hq.1 hl hq.2 hi⟩

@[simp] theorem rows_toFinite [HasFiniteRows L H] (x : H) : (toFinite x).members = rows x :=
  members_toFinite x

theorem sorted_toFinite [HasFiniteRows L H] (x : H) :
    (toFinite x).sorted = toSorted x :=
  Sorted.ext (by rw [Finite.offsets_sorted, rows_toFinite, erase_rows, offsets_toSorted])

@[simp] theorem rows_ofList (xs : List (Row L)) : rows (Finite.ofList xs) = listRows xs := rfl

@[simp] theorem rows_ofDisjointList (xs : List (Row L)) (h : Owns (listRows xs)) :
    rows (Disjoint.ofList xs h) = listRows xs := rfl

@[simp] theorem rows_ofCheck (xs : List (Row L)) (h : checkDisjoint xs = true) :
    rows (Disjoint.ofCheck xs h) = listRows xs := rfl

theorem sorted_ofList (xs : List (Row L)) :
    toSorted (Finite.ofList xs) = normalize (xs.map Prod.snd) := rfl

theorem sorted_ofCheck (xs : List (Row L)) (h : checkDisjoint xs = true) :
    toSorted (Disjoint.ofCheck xs h) = normalize (xs.map Prod.snd) := rfl

theorem offsets_ofList (xs : List (Row L)) :
    offsets (Finite.ofList xs) = offsets (xs.map Prod.snd) := offsets_normalize _

theorem offsets_ofDisjointList (xs : List (Row L)) (h : Owns (listRows xs)) :
    offsets (Disjoint.ofList xs h) = offsets (xs.map Prod.snd) := offsets_normalize _

theorem offsets_ofCheck (xs : List (Row L)) (h : checkDisjoint xs = true) :
    offsets (Disjoint.ofCheck xs h) = offsets (xs.map Prod.snd) := offsets_normalize _

theorem Disjoint.ext {x y : Disjoint L} (e : x.val = y.val) : x = y := by
  cases x; cases y; cases e; rfl

/-- Both directions preserve entire rows, including all labels at an empty span. -/
def Disjoint.finsetEquiv [DecidableEq L] :
    Disjoint L ≃ {s : Finset (Row L) // Owns (s : Set (Row L))} where
  toFun x := ⟨x.val.toFinset, (Finite.coe_toFinset x.val).symm ▸ x.owns⟩
  invFun s := ⟨Finite.ofFinset s.val, (Finite.members_ofFinset s.val).symm ▸ s.property⟩
  left_inv x := Disjoint.ext (Finite.finsetEquiv.symm_apply_apply x.val)
  right_inv s := Subtype.ext (Finite.finsetEquiv.apply_symm_apply s.val)

theorem Disjoint.relabel_id (x : Disjoint L) : x.relabel id = x :=
  Disjoint.ext (Finite.map_id x.val)

theorem Disjoint.relabel_comp {M N : Type*} (f : L → M) (g : M → N) (x : Disjoint L) :
    (x.relabel f).relabel g = x.relabel (g ∘ f) :=
  Disjoint.ext (Finite.map_comp (rowMap f) (rowMap g) x.val)

theorem Disjoint.toDisjoint_relabel {M : Type*} (f : L → M) (x : Disjoint L) :
    toDisjoint (x.relabel f) = toDisjoint x :=
  SortedDisjoint.ext (congrArg (offsets (α := Sorted)) (Finite.sorted_relabel f x.val))

theorem toDisjoint_toNamedDisjoint [HasDisjointRows L H] (x : H) :
    toDisjoint (toNamedDisjoint x) = toDisjoint x :=
  SortedDisjoint.ext (by rw [offsets_toDisjoint, offsets_toDisjoint, ← erase_rows (toNamedDisjoint x)]
                         exact (congrArg erase (rows_toFinite x)).trans (erase_rows x))

theorem toFinite_eq_iff {K : Type*} [HasFiniteRows L H] [HasFiniteRows L K] (x : H) (y : K) :
    toFinite x = toFinite y ↔ rows x = rows y := by
  rw [← rows_toFinite x, ← rows_toFinite y]
  exact ⟨congrArg Finite.members, Finite.ext⟩

theorem toNamedDisjoint_eq_iff {K : Type*} [HasDisjointRows L H] [HasDisjointRows L K]
    (x : H) (y : K) : toNamedDisjoint x = toNamedDisjoint y ↔ rows x = rows y :=
  (show _ ↔ toFinite x = toFinite y from ⟨congrArg Disjoint.val, fun h => Disjoint.ext h⟩).trans
    (toFinite_eq_iff x y)

end Silmaril.OffsetSet.Named
