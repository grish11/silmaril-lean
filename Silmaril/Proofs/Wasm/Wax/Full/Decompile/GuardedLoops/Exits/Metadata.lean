module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Labels
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Maps

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Target Binary MultiFnFrame
open GuardedLoops.Slots (pair localNames)
open GuardedLoops.Wire (NamesFit names)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire (markers indexed sorted indirect)

/-- Each loop label is followed by an unnamed conditional, each block label by its loop. -/
private def marked (xs : List (String × Bool)) :=
  xs.flatMap fun (name, gap) => if gap then [some name, none] else [some name]

private theorem marks {ns c x p ts} (h : Printed ns c x p ts) :
    ∃ xs, markers ts = marked xs := by
  induction h with
  | step | exit => exact ⟨[], by simp [markers, marked, tailText, stepCode, preorderList, Target.Instr.preorder]⟩
  | before _ _ ih | op _ _ ih =>
    obtain ⟨xs, m⟩ := ih
    exact ⟨xs, by simpa [pair, markers, preorderList, Target.Instr.preorder] using m⟩
  | @nest ns c x y nm q p is ts _ _ _ iq ip =>
    obtain ⟨us, mu⟩ := iq
    obtain ⟨vs, mv⟩ := ip
    refine ⟨(nm, false) :: (y, true) :: (us ++ vs), ?_⟩
    unfold markers at *
    simp [scopedLoop, around, preorderList, Target.Instr.preorder, mu, mv, marked]
  | @bare ns c x y q p is ts _ _ _ iq ip =>
    obtain ⟨us, mu⟩ := iq
    obtain ⟨vs, mv⟩ := ip
    refine ⟨(y, true) :: (us ++ vs), ?_⟩
    unfold markers at *
    simp [around, preorderList, Target.Instr.preorder, mu, mv, marked]

private theorem range (xs : List (String × Bool)) (n : Nat) :
    let ls := indexed (marked xs) n
    ls.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ls, n ≤ p.1 ∧ p.1 < n + 2 * ls.length := by
  induction xs generalizing n with
  | nil => simp [indexed, marked]
  | cons pair xs ih =>
    obtain ⟨name, gap⟩ := pair
    let k := if gap then 2 else 1
    have hk : 1 ≤ k ∧ k ≤ 2 := by cases gap <;> decide
    obtain ⟨ord, bounds⟩ := ih (n + k)
    have eq : indexed (marked ((name, gap) :: xs)) n =
        (n, name) :: indexed (marked xs) (n + k) := by
      cases gap <;> simp [indexed, marked, List.zipIdx_cons, k]
    rw [eq]
    simp only [List.pairwise_cons, ord, and_true, List.length_cons, List.mem_cons]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := bounds x hx; omega
    · rcases hx with rfl | hm
      · simp
      · have := bounds x hm; omega

theorem ordered {w : Root} {nm p c x ts} (h : Printed (w.names nm) c x p ts) :
    let ls := Resolve.labelNames (printedCode nm x ts w)
    ls.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ls, p.1 < 2 * ls.length := by
  obtain ⟨xs, eq⟩ := marks h
  let whole := (w.names nm).map (·, false) ++ (x, true) :: xs
  have heads : markers (printedCode nm x ts w) = marked whole := by
    unfold markers at *
    cases w <;> simp [whole, Root.names, printedCode, scopedLoop, around, preorderList, Target.Instr.preorder, eq, marked]
  change (fun ls : List (Nat × String) => ls.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ p ∈ ls, p.1 < 2 * ls.length) (indexed (markers (printedCode nm x ts w)) 0)
  rw [heads]
  simpa using range whole 0

theorem namesOk {w : Root} {nm p c x ts} (ht : Printed (w.names nm) c x p ts) (hn : NamesFit (resolved p nm x ts w)) :
    NamesOk (resolved p nm x ts w).metadata.names := by
  have ord := ordered ht
  simp [NamesFit, names, resolved, nameContentBytes, indirectSubBytes] at hn
  constructor
  · simp [resolved]
    constructor <;> constructor <;> simp <;> cbv
  · simp [resolved]
    refine ⟨indirect _ (sorted _) ?_ (by omega), indirect _ ord.1 ord.2 (by omega), ?_⟩
    · simp [localNames]; omega
    · constructor <;> simp; cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
