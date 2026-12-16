module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Languages
public import Silmaril.SSA.RAModelBridge.Thms

/-!
# Institutional contracts for the release/acquire scheduler

The resource split is on heaps. A model also supplies a root, the
whole memory with its histories and views, and the particular frame
to be preserved. No part of that memory is reset at entry.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

structure Start (A : Type) where
  root : A
  memory : Memory A
  frame : Heap A

/-- Only names used as inputs must already be reserved. The frame need
not be visible to the main thread. -/
def Start.admits (s : Start A) (names : Finset A) (h : Heap A) : Prop :=
  names ⊆ insert s.root (supp s.memory.heap) ∧ s.memory.WF ∧
    Join h s.frame s.memory.heap ∧ Sees s.memory (.inl s.root) h

/-- The visibility invariant must hold at every admissible start. -/
def CertifiedOn (names : Finset A) (c : (Std.thr A).Tr X) (P : Set (Heap A)) : Prop :=
  ∀ s : Start A, ∀ h ∈ P, s.admits names h → Certified s.root (startAt s.root c s.memory)

/-- The comparison keeps the scheduler, its private names and the exit
value, and projects memory to a heap. -/
def Standard (μ : Mode) (c : (Std.thr A).Tr X)
    (P : Set (Heap A)) (Q : Set (X × Heap A)) : Prop :=
  Native.Runs (Std.model A).Mt.withSched μ (run (St.init (Tree.forget c))) P Q

def result (μ : Mode) (s : Start A) (c : (Std.thr A).Tr X) (Q : Set (X × Heap A)) : Prop :=
  match μ with
  | .part => Correct s.root (startAt s.root c s.memory) s.frame Q
  | .tot => Total s.root (startAt s.root c s.memory) s.frame Q

def execution (μ : Mode) (names : Finset A) :
    Native.Meaning (Start A) (Heap A) X ((Std.thr A).Tr X) :=
  fun s c p q => ∀ h ∈ p, s.admits names h → result μ s c (Native.post q)

def Runs (μ : Mode) (names : Finset A) (c : (Std.thr A).Tr X)
    (P : Set (Heap A)) (Q : Set (X × Heap A)) : Prop :=
  Native.Valid (execution μ names) (Native.contract (fun _ => P) c (fun _ => Native.fiber Q))

/-- Name the source program itself, with a selected lowering to a
thread tree. Staging this lowering uses `Native.stage`. -/
def Compiled {N : Type} (lower : N → (Std.thr A).Tr X) (μ : Mode) (names : Finset A)
    (t : N) (P : Set (Heap A)) (Q : Set (X × Heap A)) : Prop :=
  (Native.room (execution μ names) (Native.codeLink lower)).Entails ∅
    (Native.contract (fun _ => P) t (fun _ => Native.fiber Q))

/-- Initialize the token store and the main thread's obligations. -/
def entry (p : Set (Concurrent.Owned (Std.thr A))) : Set (Heap A) :=
  {h | ((h, emp), Obs.obs ⊤ ∅) ∈ p}

/-- The main thread must return without unsatisfied lock obligations.
This condition covers arbitrary sums of exits, including the SSA stoup. -/
def Discharged {Γ : Ctx Std.sig} {l : Std.sig.LTy} (L : LTyR (Std.thr A).parts Γ l)
    (γ : (Std.model A).env Γ) : Prop :=
  ∀ x p O, (p, Obs.obs ⊤ O) ∈ L.at γ x → O = ∅

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire
