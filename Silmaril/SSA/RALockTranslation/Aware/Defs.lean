module

public import Silmaril.SSA.RALockTranslation.Flow.Thms

/-! Relating entire §8.8 heap threads to Neel Krishnaswami's §8.7
take and exhale actions. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (trackedSig A).R X} {s t K D : Finset A} {alloc : Bool}

/-- Forget the known-name reading while retaining every heap action
and every lock argument. -/
def plainAct : (trackedSig A).Act → (sourceSig A).Act
  | ⟨.inl k, v⟩ => baseAct A (Heap A) One ⟨k, v⟩
  | ⟨.inr (.take i), f⟩ => ⟨.inr i, f⟩
  | ⟨.inr (.give i), f⟩ => ⟨.inl (.inr (.exhale i)), f⟩

/-- Both readings use the same reply. -/
def plainReply (a : (trackedSig A).Act) : (sourceSig A).R (plainAct a) ≃ (trackedSig A).R a :=
  match a with
  | ⟨.inl _, _⟩ => Equiv.refl _
  | ⟨.inr (.take _), _⟩ => Equiv.refl _
  | ⟨.inr (.give _), _⟩ => Equiv.refl _

/-- The unrestricted reading of a whole known-name tree. -/
noncomputable def plain (c : Tree (trackedSig A).R X) : Tree (sourceSig A).R X :=
  Tree.mapSig plainAct plainReply c

/-- With allocation, bound the hidden names of incoming heaps by
D. Without allocation they can be arbitrary. Gives are determinate. -/
def coveredAct (alloc : Bool) (D : Finset A) : (trackedSig A).Act → Prop
  | ⟨.inl k, _⟩ => alloc = false → k ≠ .alloc
  | ⟨.inr (.take _), f⟩ => alloc = true → ∀ p ∈ f.sat (), supp p ⊆ D ∪ supp (X := Fam A Unit (Heap A)) f
  | ⟨.inr (.give _), f⟩ => f.Determinate

end SSA.RALockTranslation
