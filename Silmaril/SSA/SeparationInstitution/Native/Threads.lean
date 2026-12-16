module

public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-!
# Contracts on arbitrary annotated thread trees

Unlike a closed region, a tree can stop. Use two disjoint sorts of
exit, with the final known names at both and the lockset in total mode.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Native

open _root_.SSA _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 W X F : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 F] (M : Machine 𝔸 S W) (sem : F → Set (Part 𝔸 W F))

def threads (D : Finset 𝔸) :
    Meaning Unit (Part 𝔸 W F) (Finset 𝔸 × Option X) (Tree (thrSigF 𝔸 F S).R X) :=
  fun _ c p q => ∀ h ∈ p, M.SafeD sem
    (fun E => post (fun x => q (E, some x))) (fun E => q (E, none)) D c h

def totalThreads (lvl : F → ℕ) (D : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ) :
    Meaning Unit (Part 𝔸 W F) (Finset ℕ × Finset 𝔸 × Option X) (Tree (thrSigF 𝔸 F S).R X) :=
  fun _ c p q => ∀ h ∈ p, M.SafeDTot True sem lvl
    (fun K E => post (fun x => q (K, E, some x))) (fun K E => q (K, E, none)) D c h m O

def ThreadSafe (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 F S).R X) (P : Set (Part 𝔸 W F))
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W F)) (stop : Finset 𝔸 → Set (Part 𝔸 W F)) : Prop :=
  Valid (threads M sem D)
    (contract (fun _ => P) c (fun _ y => y.2.elim (stop y.1) (fiber (Q y.1))))

def ThreadTotal (lvl : F → ℕ) (D : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ)
    (c : Tree (thrSigF 𝔸 F S).R X) (P : Set (Part 𝔸 W F))
    (Q : PostT 𝔸 W F X) (stop : PostP 𝔸 W F) : Prop :=
  Valid (totalThreads M sem lvl D m O)
    (contract (fun _ => P) c (fun _ y => y.2.2.elim (stop y.1 y.2.1) (fiber (Q y.1 y.2.1))))

variable {M sem} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {P : Set (Part 𝔸 W F)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {stop : Finset 𝔸 → Set (Part 𝔸 W F)}
  {lvl : F → ℕ} {m : WithTop ℕ} {O : Finset ℕ} {U : PostT 𝔸 W F X} {V : PostP 𝔸 W F}

theorem thread_iff : ThreadSafe M sem D c P Q stop ↔ ∀ h ∈ P, M.SafeD sem Q stop D c h :=
  (contract_iff _ _ _ _).trans ⟨fun h => h (), fun h _ => h⟩

theorem total_thread_iff :
    ThreadTotal M sem lvl D m O c P U V ↔ ∀ h ∈ P, M.SafeDTot True sem lvl U V D c h m O :=
  (contract_iff _ _ _ _).trans ⟨fun h => h (), fun h _ => h⟩

theorem ThreadTotal.forget (h : ThreadTotal M sem lvl D m O c P U V) :
    ThreadSafe M sem D c P (fun E => {y | ∃ K, y ∈ U K E}) (fun E => {p | ∃ K, p ∈ V K E}) :=
  thread_iff.mpr fun p hp => (total_thread_iff.mp h p hp).safeD

theorem ThreadSafe.frame (h : ThreadSafe M sem D c P Q stop) (f : Part 𝔸 W F) :
    ThreadSafe M sem D c ((resource _).sep P {f}) (Machine.framePostD Q f)
      (Machine.frameStopD stop f) := by
  apply thread_iff.mpr
  rintro _ ⟨p, _, j, hp, rfl⟩
  exact (thread_iff.mp h p hp).frame j

theorem ThreadTotal.frame (h : ThreadTotal M sem lvl D m O c P U V) (f : Part 𝔸 W F) :
    ThreadTotal M sem lvl D m O c ((resource _).sep P {f}) (Machine.framePostT U f)
      (Machine.frameStop V f) := by
  apply total_thread_iff.mpr
  rintro _ ⟨p, _, j, hp, rfl⟩
  exact (total_thread_iff.mp h p hp).frame j

end Silmaril.SSA.SeparationInstitution.Native
