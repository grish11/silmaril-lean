module

import Silmaril.Machine.PomsetRun.While.Infinite.Thms
import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Locality.Thms

/-! # A wrapping byte counter with a coherent infinite SC execution -/

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Machine.PomsetRun Silmaril.Machine.PomsetRun.While
open Silmaril.Memory (Event)

private def body : Cmd Bool UInt8 := .assign false (.bin (· + ·) (.var false) (.val 1))
private def counter : Cmd Bool UInt8 := .whileDo (.lit true) body

private def heap : ℕ → Bool → UInt8
  | 0 => fun _ => 255
  | n + 1 => Function.update (heap n) false (heap n false + 1)

private def round (n : ℕ) : List (Event Unit Bool UInt8) :=
  [.fence (), .load () false (heap n false), .fence (), .store () false (heap n false + 1)]

private theorem round_runs (n : ℕ) :
    ∃ P ∈ Pomset.While.seq ((BExp.lit true).ppoAt true) (WhilePO.program body),
      Runs scProgram P (heap n) (round n) (heap (n + 1)) := by
  let d : Act Bool UInt8 := .skip
  let r : Act Bool UInt8 := .read false (heap n false)
  let w : Act Bool UInt8 := .write false (heap n false + 1)
  let reads : TPomset Bool UInt8 := .par (.single r) (.single d)
  let writes := reads.seq (.single w)
  have hb : writes ∈ WhilePO.program body :=
    ⟨reads, _, ⟨.single r, _, .single d, 1, ⟨_, rfl⟩, rfl, rfl⟩, rfl⟩
  refine ⟨_, ⟨.single d, rfl, writes, hb, rfl⟩, ?_, ?_⟩
  · have hr : reads.IsLinearization [r, d] :=
      Pomset.IsLinearization.par_of_split [.inl r, .inr d]
        (Pomset.isLinearization_single r) (Pomset.isLinearization_single d)
    exact (Pomset.isLinearization_single d).seq_append
      (hr.seq_append (Pomset.isLinearization_single w))
  · exact .stepL (.fence _ _) (.stepL (.load _ _ _) (.stepL (.fence _ _)
      (.stepL (.store _ _ _ _) .refl)))

-- Every completed round increments the counter. The first wraps 255 to 0.
-- The second cell stays at 255 even between round boundaries.
example : ∃ (a : ℕ → Event Unit Bool UInt8) (p : ℕ → Bool → UInt8),
    RunsForever scProgram (WhilePO.program counter) a p ∧
    (∀ n, p (4 * n) = heap n) ∧ p 4 false = 0 ∧ (∀ i, p i true = 255) := by
  obtain ⟨a, p, run, hb, ha⟩ := Infinite.runsForever_loop round_runs (fun _ => by simp [round])
  have hoff (n) : Infinite.offset (fun k => (round k).length) n = 4 * n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Infinite.offset, ih, Nat.mul_succ]; rfl
  simp only [hoff] at hb ha
  change RunsForever scProgram (WhilePO.program counter) a p at run
  have untouched (i) : ¬ (SparcTsoSC.eventAct (a i)).IsWriteTo true := by
    have hr := ha (i / 4) ⟨i % 4, by change i % 4 < 4; omega⟩
    have he : 4 * (i / 4) + i % 4 = i := by omega
    simp only [he] at hr
    have hmem : a i ∈ round (i / 4) := hr.symm ▸ List.get_mem _ _
    simp only [round, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> rw [h] <;> simp [SparcTsoSC.eventAct, Act.IsWriteTo]
  refine ⟨a, p, run, hb, ?_, fun i => (Locality.runsForever_preserves run untouched i).trans ?_⟩
  · have := congrFun (hb 1) false
    simpa [heap] using this
  · exact congrFun (hb 0) true

-- No bounded unrolling can select a false outcome for this test.
example (s t : Bool → UInt8) (es : List (Event Unit Bool UInt8)) :
    ¬ Finishes scProgram (WhilePO.program counter) s es t := by
  intro h
  obtain ⟨n, P, hp, _⟩ := (finishes_while_iff (.lit true)).mp h
  have empty (k) : ∀ Q, Q ∉ unrollPo (.lit true) body.ppo k := by
    induction k with
    | zero =>
      intro Q hq
      exact Bool.noConfusion (congrArg Prod.snd hq)
    | succ k ih =>
      rintro _ ⟨_, _, _, ⟨_, _, R, hr, _⟩, _⟩
      exact ih R hr
  exact empty n P hp

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC
