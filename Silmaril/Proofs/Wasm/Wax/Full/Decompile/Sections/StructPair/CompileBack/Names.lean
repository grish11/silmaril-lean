module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs

/-! Every successful encoding of a nonempty type-name map contributes bytes to the name body. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Binary Binary.MultiFnFrame

private def Positive (e : Enc Unit) : Prop :=
  ∀ s t, e.run s = .ok ((), t) → 0 < t.bytes.size

private def Keeps (e : Enc Unit) : Prop :=
  ∀ s t, e.run s = .ok ((), t) → 0 < s.bytes.size → 0 < t.bytes.size

private theorem after {α : Type} {e : Enc α} {f : α → Enc Unit}
    (hf : ∀ x, Positive (f x)) : Positive (e >>= f) := by
  intro s t h
  rw [StateT.run_bind] at h
  cases he : e.run s with
  | error _ => rw [he] at h; cases h
  | ok p => rw [he] at h; exact hf p.1 p.2 t h

private theorem thenKeep {e f : Enc Unit} (he : Keeps e) (hf : Keeps f) :
    Keeps (do e; f) := by
  intro s t h hp
  rw [StateT.run_bind] at h
  cases ha : e.run s with
  | error _ => rw [ha] at h; cases h
  | ok p => rw [ha] at h; exact hf p.2 t h (he s p.2 ha hp)

private theorem thenPositive {e f : Enc Unit} (he : Positive e) (hf : Keeps f) :
    Positive (do e; f) := by
  intro s t h
  rw [StateT.run_bind] at h
  cases ha : e.run s with
  | error _ => rw [ha] at h; cases h
  | ok p => rw [ha] at h; exact hf p.2 t h (he s p.2 ha)

private theorem subsection (i : Nat) (o : Out) :
    Positive (do byte i; u32 o.bytes.size "subsection size"; bytes o.bytes.toList) := by
  intro s t h
  unfold u32 at h
  cases hw : u32? o.bytes.size "subsection size" with
  | error _ => simp [hw, byte, bytes, StateT.run_bind, fail] at h; cases h
  | ok bs =>
    simp [hw, byte, bytes, StateT.run_bind] at h
    cases h
    simp; omega

private theorem direct (i : Nat) (l : List (Nat × String)) (h : l ≠ []) :
    Positive (nameSubsection i l) := by
  simp only [nameSubsection, List.isEmpty_eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
  exact after fun _ => after fun o => subsection i o

private theorem keepDirect (i : Nat) (l : List (Nat × String)) : Keeps (nameSubsection i l) := by
  by_cases h : l = []
  · subst l; intro s t e; cases e; exact id
  · exact fun s t e _ => direct i l h s t e

private theorem keepIndirect (i : Nat) (l : List (Nat × List (Nat × String))) :
    Keeps (indirectNameSubsection i l) := by
  by_cases h : l = []
  · subst l; intro s t e; cases e; exact id
  · have hpos : Positive (indirectNameSubsection i l) := by
      simp only [indirectNameSubsection, List.isEmpty_eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact after fun _ => after fun o => subsection i o
    exact fun s t e _ => hpos s t e

/-- Nonempty type names force at least one byte, irrespective of every other map. -/
public theorem body_nonempty (n : Target.Names) (hn : n.types ≠ []) (o : Out)
    (h : run (nameBody n true) = .ok o) : o.bytes.isEmpty = false := by
  have hp : Positive (nameBody n true) := by
    cases hm : n.module <;> simp only [nameBody, hm, ↓reduceIte]
    all_goals
      repeat' first | apply thenPositive (direct 4 _ hn) | (apply after; intro _)
      repeat' first | apply keepDirect | apply keepIndirect | apply thenKeep
  unfold run at h
  cases he : (nameBody n true).run {} with
  | error _ => rw [he] at h; cases h
  | ok p =>
    rw [he] at h
    have heq : p.2 = o := Except.ok.inj h
    have := hp {} p.2 he
    rw [heq] at this
    simp [Array.isEmpty, Nat.ne_of_gt this]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
