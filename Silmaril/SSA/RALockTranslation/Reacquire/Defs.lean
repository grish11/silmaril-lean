module

public import Silmaril.SSA.RALockTranslation.Retired.Thms
public import Silmaril.SSA.RALockTranslation.Pointers.Thms

/-! A private deallocation and a guarded read across two sections in
Neel Krishnaswami's heap and RA thread models. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Guard the exact current heap. Older messages need not have these values. -/
noncomputable def fixedHeap (h : Heap A) : HInv A (Val A) where
  pred σ := σ = h.val
  s := supp h
  smul π hp _ he := by
    rw [he]
    exact congrArg Heap.val (supp_supports h π hp)
  dom _ _ e e' _ := by rw [e, e']

noncomputable def fixedRegistry (l : A) (h : Heap A) : Registry A Unit One where
  inv _ := fixedHeap h
  key _ := l
  sort _ := ()
  index _ := ()
  inj := one_inj (fixedHeap h) l

/-- Free x in one section, relinquish the lock, then reacquire to read y. -/
noncomputable def freeThenRead (l τ x y : A) (h : Heap A) :
    Tree (raLockSig A (Val A) One).R (Val A × A) :=
  let g := fixedRegistry l h
  (locked (g.family ()) l (Tree.op (⟨.free, x⟩ : (heapSig A).Act)) τ).bind
    fun p => locked (g.family ()) l (headRead y) p.2

/-- No live private locations. The answer is the guarded value. -/
def readBack (v : Val A) : Set (Val A × Heap A) := {p | p.1 = v ∧ p.2 = Heap.empty}

end SSA.RALockTranslation
