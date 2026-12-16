module

public import Silmaril.SSA.HeapLocal.Frame.Thms

/-! # Sequencing independent global computations, heap note §§5.1, 5.3 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice

variable {A H U V W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H]
  [Nominal A U] [Nominal A V] [Nominal A W]

/-- Keep the result of the first computation in scope while running the second. -/
def collect (t : U → V → W) (x : U) (p : H × V) : Out A (H × W) :=
  Out.ok ∅ (p.1, t x p.2)

theorem collect_smul {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    (π : FinPerm A) (x : U) (p : H × V) :
    π • collect (A := A) t x p = collect t (π • x) (π • p) := by
  simp [collect, ht]

theorem collect_support {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    (x : U) : FunSupports (↑(supp (𝔸 := A) x) : Set A) (collect (A := A) (H := H) t x) :=
  fun π h p => by rw [collect_smul (H := H) ht, supp_supports x π h]

noncomputable def next (d : Global A V H) (t : U → V → W) (p : H × U) : Out A (H × W) :=
  Out.bind (d.val p.1) (collect t p.2)

theorem next_support {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {d : Global A V H} {s : Finset A} (hs : FunSupports (↑s : Set A) d.val) :
    FunSupports (↑s : Set A) (next d t) := fun π h p => by
  rw [next, Out.bind_smul ⟨_, collect_support (H := H) ht p.2⟩ ⟨_, collect_support (H := H) ht (π • p.2)⟩ π
    (collect_smul (H := H) ht π p.2), hs π h]; rfl

noncomputable def seq (c : Global A U H) (d : Global A V H) (t : U → V → W)
    (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y)) : Global A W H :=
  c.bind ⟨next d t, ⟨_, next_support ht d.property.choose_spec⟩⟩

noncomputable def leftFirst (c : Global A U H) (d : Global A V H) : Global A (U × V) H :=
  seq c d Prod.mk fun _ _ _ => rfl

noncomputable def rightFirst (c : Global A U H) (d : Global A V H) : Global A (U × V) H :=
  seq d c (fun y x => (x, y)) fun _ _ _ => rfl

variable [Store A H] {X Y : Family A H}

/-- Global results use the ordinary product. Forget only the compatibility witness
and the redundant joint footprint of the separating pair. -/
def forgetPair (w : H × tensor X Y) : Out A (H × (X × Y)) :=
  Out.ok ∅ (w.1, (w.2.fst, w.2.snd))

noncomputable def framePair (o : Out A (tensor X Y)) (g : H) : Out A (H × (X × Y)) :=
  Out.bind (frame (tensor X Y) o g) forgetPair

end Silmaril.SSA.HeapLocal
