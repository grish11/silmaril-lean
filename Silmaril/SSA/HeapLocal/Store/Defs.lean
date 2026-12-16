module

public import Silmaril.SSA.HeapSlice.ValueHeap.Thms
public import Silmaril.SSA.HeapSlice.Thms

/-!
# Uniform access to the two heap representations

The state monad uses the finite domain and union operations of §1.2.
The instances below use Krishnaswami's heaps and the heap slice's
generalization to arbitrary nominal values.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice

class Store (A H : Type) [DecidableEq A] [NomSepAlg A H] where
  dom : H → Finset A
  union : H → H → H
  join_iff {h g w : H} : SepAlg.Join h g w ↔ Disjoint (dom h) (dom g) ∧ w = union h g
  union_dom (h g : H) : dom (union h g) = dom h ∪ dom g
  union_assoc (h g w : H) : union (union h g) w = union h (union g w)
  smul_dom (π : FinPerm A) (h : H) : dom (π • h) = (dom h).map π.toEmbedding
  smul_union (π : FinPerm A) (h g : H) : π • union h g = union (π • h) (π • g)
  dom_subset_supp [Infinite A] (h : H) : dom h ⊆ supp (𝔸 := A) h

variable {A V : Type} [DecidableEq A]

instance : Store A (Heap A) where
  dom := Heap.dom
  union := Heap.union
  join_iff := Heap.join_iff
  union_dom _ _ := rfl
  union_assoc := Heap.union_assoc
  smul_dom := Heap.smul_dom
  smul_union := Heap.smul_union
  dom_subset_supp := Heap.dom_subset_supp

instance [Nominal A V] : Store A (ValueHeap A V) where
  dom := ValueHeap.dom
  union := ValueHeap.union
  join_iff := ValueHeap.join_iff
  union_dom _ _ := rfl
  union_assoc := ValueHeap.union_assoc
  smul_dom := ValueHeap.smul_dom
  smul_union := ValueHeap.smul_union
  dom_subset_supp := ValueHeap.dom_subset_supp

variable {H : Type} [NomSepAlg A H] [Store A H] {X Y : Family A H}

/-- The atom argument also selects the nominal action on the heap. -/
abbrev domain (A : Type) {H : Type} [DecidableEq A] [NomSepAlg A H] [Store A H] (h : H) :=
  Store.dom (A := A) h

@[simp] theorem domain_heap (h : Heap A) : domain A h = h.dom := rfl

@[simp] theorem domain_valueHeap [Nominal A V] (h : ValueHeap A V) : domain A h = h.dom := rfl

theorem Store.smul_mem_dom {π : FinPerm A} {l : A} {w : H} :
    π l ∈ domain A (π • w) ↔ l ∈ domain A w := by
  simp [domain, Store.smul_dom]

theorem Store.join_dom {h g w : H} (e : SepAlg.Join h g w) : domain A w = domain A h ∪ domain A g := by
  rw [(Store.join_iff (A := A)).mp e |>.2]
  exact Store.union_dom h g

theorem Store.union_comm {h g : H} (e : Disjoint (domain A h) (domain A g)) :
    Store.union A h g = Store.union A g h :=
  ((Store.join_iff (A := A)).mp (SepAlg.join_comm (Store.join_iff.mpr ⟨e, rfl⟩))).2

/-- Construct a separating tensor pair by taking the union of its disjoint heaps. -/
def joint (x : X) (y : Y) (h : Disjoint (domain A (X.fp x)) (domain A (Y.fp y))) :
    tensor X Y :=
  ⟨x, y, Store.union A (X.fp x) (Y.fp y), Store.join_iff.mpr ⟨h, rfl⟩⟩

theorem joint_pinned {U V : Obj A} (x : U) (y : V) (h : Disjoint (U.fp x).dom (V.fp y).dom) :
    joint x y h = HeapSlice.pair x y h := rfl

theorem separate_inputs (p : tensor X Y) : Disjoint (domain A (X.fp p.fst)) (domain A (Y.fp p.snd)) :=
  (Store.join_iff.mp p.join).1

theorem joint_domain (x : X) (y : Y) (h : Disjoint (domain A (X.fp x)) (domain A (Y.fp y))) :
    domain A ((tensor X Y).fp (joint x y h)) = domain A (X.fp x) ∪ domain A (Y.fp y) :=
  Store.union_dom _ _

end Silmaril.SSA.HeapLocal
