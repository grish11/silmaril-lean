module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Complete

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Target
open GuardedLoops.Slots (pair)

private def markers (ts : List TInstr) :=
  (preorderList ts).filterMap fun
    | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
    | _ => none

private def gaps (xs : List String) := xs.flatMap fun x => [some x, none]

private theorem marks {p c x ts} (h : TextArm c x p ts) :
    ∃ xs, xs.length = children p ∧ "e" ∉ xs ∧ markers ts = gaps xs := by
  induction h with
  | exit => exact ⟨[], rfl, by simp, by simp [markers, gaps, tailText, stepCode, preorderList, Target.Instr.preorder]⟩
  | op a _ ih =>
    obtain ⟨xs, eq, fresh, m⟩ := ih
    refine ⟨xs, eq, fresh, ?_⟩
    simpa [pair, markers, preorderList, Target.Instr.preorder] using m
  | @child c x y q p is ts hy _ _ iq ip =>
    obtain ⟨us, lu, fu, mu⟩ := iq
    obtain ⟨vs, lv, fv, mv⟩ := ip
    refine ⟨y :: (us ++ vs), by simp [lu, lv, children], by simp [Ne.symm hy, fu, fv], ?_⟩
    unfold markers at *
    simp [around, preorderList, Target.Instr.preorder, mu, mv, gaps]

private def indexed (ls : List (Option String)) (n : Nat) :=
  (ls.zipIdx n).filterMap fun (l, k) => l.map (k, ·)

private theorem zipped (xs : List String) (n : Nat) : indexed (gaps xs) n = numbered n xs := by
  induction xs generalizing n <;> simp_all [indexed, gaps, numbered, List.zipIdx_cons]

theorem labels {p c x ts} (h : TextArm c x p ts) :
    ∃ xs, xs.length = children p ∧ "e" ∉ xs ∧
      Resolve.labelNames (textCode x ts) = (0, "e") :: numbered 1 (x :: xs) := by
  obtain ⟨xs, len, fresh, eq⟩ := marks h
  refine ⟨xs, len, fresh, ?_⟩
  change indexed (markers (textCode x ts)) 0 = _
  have m : markers (textCode x ts) = some "e" :: gaps (x :: xs) := by
    unfold markers at *
    simp [textCode, around, preorderList, Target.Instr.preorder, eq, gaps]
  rw [m, ← zipped]
  simp [indexed, List.zipIdx_cons]

private theorem range (xs : List String) (n : Nat) :
    (numbered n xs).length = xs.length ∧
    (numbered n xs).Pairwise (fun a b => a.1 < b.1) ∧
    ∀ p ∈ numbered n xs, n ≤ p.1 ∧ p.1 < n + 2 * xs.length := by
  induction xs generalizing n with
  | nil => simp [numbered]
  | cons x xs ih =>
    obtain ⟨len, sort, b⟩ := ih (n + 2)
    simp only [numbered, List.length_cons, len, List.pairwise_cons, sort, and_true, true_and]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := b a ha; omega
    · rcases List.mem_cons.mp ha with rfl | hm
      · simp
      · have := b a hm; omega

theorem ordered {p c x ts} (h : TextArm c x p ts) :
    let ls := Resolve.labelNames (textCode x ts)
    ls.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ls, p.1 < 2 * ls.length := by
  obtain ⟨xs, _, _, eq⟩ := labels h
  rw [eq]
  obtain ⟨len, sort, b⟩ := range (x :: xs) 1
  simp only [List.pairwise_cons, sort, and_true, List.length_cons, len]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have := b a ha; omega
  · rcases List.mem_cons.mp ha with rfl | hm
    · simp
    · have := b a hm; simp only [List.length_cons] at this; omega

theorem productionLabels {p m} (h : Admitted p m) :
    ∃ o xs, Pipeline.toOutput {} m = .ok o ∧ xs.length = children p + 1 ∧
      "e" ∉ xs ∧ o.metadata.names.labels = [(0, (0, "e") :: numbered 1 xs)] := by
  obtain ⟨x, ts, hx, ht, _, _, out⟩ := lowered h
  obtain ⟨xs, len, fresh, eq⟩ := labels ht
  exact ⟨_, x :: xs, out, by simp [len], by simp [Ne.symm hx, fresh], by simp [GuardedLoops.output, eq]⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
