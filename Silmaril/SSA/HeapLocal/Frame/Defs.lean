module

public import Silmaril.SSA.HeapLocal.Global.Defs

/-! # Realisation by one uniform outcome for all frames, heap note §5.2 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X : Family A H} {b : Bool}

/-- The left-biased union is used only on disjoint heaps in the frame law. -/
def withFrame (X : Family A H) (g : H) (x : X) : Out A (H × X) :=
  Out.ok ∅ (Store.union A (X.fp x) g, x)

noncomputable def frame (X : Family A H) (o : Out A X) (g : H) : Out A (H × X) :=
  Out.bind o (withFrame X g)

def Realises (c : Global A X H) (a : T b X) : Prop :=
  ∀ g, Disjoint (domain A a.heap) (domain A g) → c.val (Store.union A a.heap g) = frame X a.run g

def wp (X : Family A H) (c : Global A X H) : Set (H) :=
  {h | ∃ a : T false X, a.heap = h ∧ Realises c a}

/-- Behaviour prescribed by the local result, undefined outside extensions of the input. -/
noncomputable def onExtensions (a : T b X) (w : H) : Out A (H × X) :=
  open Classical in
  if h : ∃ g, SepAlg.Join a.heap g w then frame X a.run h.choose else Out.fail

theorem withFrame_smul (X : Family A H) (g : H) (π : FinPerm A) (x : X) :
    π • withFrame X g x = withFrame X (π • g) (π • x) := by
  simp [withFrame, Store.smul_union]

theorem withFrame_support (X : Family A H) (g : H) :
    FunSupports (↑(supp (𝔸 := A) g) : Set A) (withFrame X g) :=
  fun π h x => by rw [withFrame_smul, supp_supports g π h]

theorem frame_smul (X : Family A H) (o : Out A X) (g : H) (π : FinPerm A) :
    π • frame X o g = frame X (π • o) (π • g) :=
  Out.bind_smul ⟨_, withFrame_support X g⟩ ⟨_, withFrame_support X (π • g)⟩ π (withFrame_smul X g π) o

theorem frame_ok {B : Finset A} (x : X) (g : H) (h : Disjoint B (supp g)) :
    frame X (Out.ok B x) g = Out.ok B (Store.union A (X.fp x) g, x) := by
  rw [frame, Out.bind_ok (withFrame_support X g) h, withFrame, Out.hide_ok, Finset.union_empty]

@[simp] theorem frame_fail (X : Family A H) (g : H) : frame X Out.fail g = Out.fail := rfl

theorem frame_hide {B : Finset A} (o : Out A X) (g : H) (h : Disjoint B (supp g)) :
    frame X (Out.hide B o) g = Out.hide B (frame X o g) :=
  Out.bind_hide (withFrame_support X g) h o

end Silmaril.SSA.HeapLocal
