module

public import Silmaril.Cerberus.Bmc.PwTCell.Defs
public import Silmaril.Machine.PwTTrace.Thms
public import Silmaril.Semantics.PwT.Examples.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.PwTCell

open Silmaril.Cerberus.Bmc.PwTCell Silmaril.Semantics.PwT Silmaril.Machine.PwTTrace

private theorem reader_denotes (r : Byte) :
    Denotes thread (.read dest cell .relaxed) (reader r) := by
  apply Denotes.read (v := fun _ => r.val) (g := fun _ => .tt)
  constructor
  · simp [reader, Model.ofNamed, Exclusive]
  · intro e he
    change e ∈ [1] at he
    simp [reader, ofNamed_label, he, load]
  · intro e w
    simp [readPre, reader, Model.ofNamed]
  · intro e he w
    simp [reader, Model.ofNamed] at he
    simp [reader, Model.ofNamed, he]
  · intro D inst p s
    have same : inst = (fun e => Classical.propDecidable (D e)) := Subsingleton.elim _ _
    subst inst
    classical
    exact readPT_fallback [1] dest cell (fun _ => r.val) (fun _ => .tt) D dest s
      (by simp [Formula.Tautology]) p
  · intro w; simp [reader, Model.ofNamed]
  · simp [reader, ofNamed_dep]
  · intro _; rfl

theorem result_denotes (v r : Byte) : Denotes thread (program v) (result v r) := by
  have a := literal_store 0 thread cell v.val
  have b := reader_denotes r
  refine .seq a b ((buildSeq_iff (denotes_wf a) (denotes_wf b) _ _ _).mpr ?_)
  simp [literalWrites, reader, Model.ofNamed, dep_irrefl]

theorem result_complete (v r : Byte) : (result v r).Complete := by
  refine ⟨denotes_wf (result_denotes v r), ?_, ?_⟩
  · intro e he w
    change e ∈ [0, 1] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact holds_tt w
    · change (Formula.ff.disj (writePT cell (.val v.val) .tt (.q cell))).Holds w
      simp [writePT, Formula.substLoc, Formula.substQ]
  · intro w
    change (Formula.tt.conj (writePT cell (.val v.val) .tt .tt)).Holds w
    exact (holds_conj ..).mpr ⟨holds_tt w, holds_tt w⟩

/-- Assigning the initial cell value does not constrain the returned label. -/
theorem joint_at (i v r : Byte) :
    let P := result v r
    ∃ w : World, w.loc cell = i.val ∧ w.ereg 1 = r.val ∧ P.Agrees w ∧ P.termination.Holds w ∧
      ∀ e ∈ P.events, (P.pre e).Holds w := by
  let w : World := ⟨fun _ => i.val, fun _ => 0, fun _ => r.val, fun _ => false⟩
  have h := result_complete v r
  refine ⟨w, rfl, rfl, ?_, h.term w, fun e he => h.pre e he w⟩
  change ∀ e b, (e, b) ∈ [(1, r.val)] → r.val = b
  simp

theorem schedule_result_iff (v r : Byte) (xs : List Action) :
    Schedule (result v r) xs ↔ xs = word v r := by
  apply schedule_chain_iff
  · intro e
    change Nat at e
    change e ∈ [0, 1] ↔ e < 2
    simp; omega
  · rintro ⟨i, hi⟩
    change i < 2 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · intro i j
    simp only [result, buildSeq_dep]
    change (i.val ∈ [0, 1] ∧ j.val ∈ [0, 1] ∧ i.val < j.val) ↔ i.val < j.val
    have hi : i.val < 2 := i.isLt
    have hj : j.val < 2 := j.isLt
    simp; omega

theorem memory_iff (i v r t : Byte) :
    memory.MTr i (word v r) t ↔ r = v ∧ t = v := by
  simp [word, Cslib.LTS.MTr.cons_iff, memory, store, load, Fin.val_inj, eq_comm]

theorem realizes_result_iff {O : Type*} (emit : Action → List O) (out : List O)
    (i v r t : Byte) :
    Realizes (result v r) memory id emit i out t ↔
      r = v ∧ t = v ∧ (word v r).flatMap emit = out := by
  have h := result_complete v r
  simp [Realizes, h.wf, joint_of_complete h, schedule_result_iff, memory_iff, and_assoc]

end Silmaril.Proofs.Cerberus.Bmc.PwTCell
