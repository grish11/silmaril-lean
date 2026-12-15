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

private def triples (xs : List (String × String)) := xs.flatMap fun (a, b) => [some a, some b, none]

private theorem marks {ns c x p ts} (h : Printed ns c x p ts) :
    ∃ xs, markers ts = triples xs := by
  induction h with
  | exit => exact ⟨[], by simp [markers, triples, tailText, stepCode, preorderList, Target.Instr.preorder]⟩
  | op a _ ih =>
    obtain ⟨xs, m⟩ := ih
    exact ⟨xs, by simpa [pair, markers, preorderList, Target.Instr.preorder] using m⟩
  | @nest ns c x y nm q p is ts _ _ _ iq ip =>
    obtain ⟨us, mu⟩ := iq
    obtain ⟨vs, mv⟩ := ip
    refine ⟨(nm, y) :: (us ++ vs), ?_⟩
    unfold markers at *
    simp [scopedLoop, around, preorderList, Target.Instr.preorder, mu, mv, triples]

private theorem range (xs : List (String × String)) (n : Nat) :
    let ls := indexed (triples xs) n
    ls.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ls, n ≤ p.1 ∧ p.1 < n + 2 * ls.length := by
  induction xs generalizing n with
  | nil => simp [indexed, triples]
  | cons pair xs ih =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨ord, bounds⟩ := ih (n + 3)
    have eq : indexed (triples ((a, b) :: xs)) n =
        (n, a) :: (n + 1, b) :: indexed (triples xs) (n + 3) := by
      simp [indexed, triples, List.zipIdx_cons]
    rw [eq]
    simp only [List.pairwise_cons, ord, and_true, List.length_cons, List.mem_cons]
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · rcases hx with rfl | hm
      · simp
      · have := bounds x hm; omega
    · have := bounds x hx; omega
    · rcases hx with rfl | rfl | hm
      · simp
      · simp; omega
      · have := bounds x hm; omega

theorem ordered {nm p c x ts} (h : Printed [nm] c x p ts) :
    let ls := Resolve.labelNames (printedCode nm x ts)
    ls.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ ls, p.1 < 2 * ls.length := by
  obtain ⟨xs, eq⟩ := marks h
  have heads : markers (printedCode nm x ts) = triples ((nm, x) :: xs) := by
    unfold markers at *
    simp [printedCode, scopedLoop, around, preorderList, Target.Instr.preorder, eq, triples]
  change (fun ls : List (Nat × String) => ls.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ p ∈ ls, p.1 < 2 * ls.length) (indexed (markers (printedCode nm x ts)) 0)
  rw [heads]
  simpa using range ((nm, x) :: xs) 0

theorem namesOk {nm p c x ts} (ht : Printed [nm] c x p ts) (hn : NamesFit (resolved p nm x ts)) :
    NamesOk (resolved p nm x ts).metadata.names := by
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
