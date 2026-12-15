module

public import Silmaril.Semantics.PwT.Examples.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

private theorem literal_eval (x : Loc) (v : Value) (p : Formula) (w : World) :
    (writePT x (.val v) .tt p).Holds w ↔ p.Holds ((w.setQ x true).setLoc x v) := by
  simp only [writePT, Formula.Holds, eval_substQ, eval_substLoc]
  rfl

theorem literal_complete (es : List Event) (α : ThreadId) (x : Loc) (v : Value) :
    (literalWrites es α x v).Complete := by
  refine ⟨?_, fun _ _ w => holds_tt w, fun w => holds_tt w⟩
  apply wf_update _ (fun w => (w.setQ x true).setLoc x v)
  · exact fun _ p w => literal_eval x v p w
  · exact fun _ h => h
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => Iff.rfl

private theorem literal_write (e : Event) (α : ThreadId) (x : Loc) (v : Value) :
    Write (literalWrites [e] α x v) α x (.val v) .relaxed (fun _ => v) := by
  constructor
  · simp [Exclusive, literalWrites, Model.ofNamed]
  · intro d hd
    change d ∈ [e] at hd
    simp [literalWrites, ofNamed_label, hd]
  · intro d w _
    unfold writePre
    split
    · simp [Formula.Holds, Formula.eval, Expr.eval]
    · exact holds_tt w
  · exact fun _ _ _ => Iff.rfl
  · exact fun _ _ _ _ => Iff.rfl
  · intro D p w
    change (writePT x (.val v) .tt p).Holds w ↔
      (writePT x (.val v) (.disj .tt .ff) p).Holds w
    simp only [writePT, Formula.Holds, eval_substQ]
    rfl
  · intro w
    change Formula.tt.Holds w ↔ (Formula.tt.disj .ff).Holds w
    simp
  · intro d c h
    obtain ⟨hd, hc⟩ := dep_support _ h
    change d ∈ [e] at hd
    change c ∈ [e] at hc
    rw [List.mem_singleton.mp hd, List.mem_singleton.mp hc] at h
    exact dep_irrefl _ _ h
  · rfl
  · intro _ _
    exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩, BEq.rfl⟩

theorem literal_store (e : Event) (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.write x .relaxed (.val v)) (literalWrites [e] α x v) :=
  .write (literal_write e α x v)

theorem optionalLiteral_write (e : Event) (α : ThreadId) (x : Loc) (v : Value) (present : Bool) :
    Write (optionalLiteral e α x v present) α x (.val v) .relaxed (fun _ => v) := by
  cases present
  · constructor <;> simp [optionalLiteral, Model.init, Model.ofNamed, Model.enabled, Exclusive,
      writePre, Formula.Equiv, Formula.Entails, Model.dep, Formula.tt, Formula.substERegVal,
      Formula.mapExpr, Formula.disjList, Expr.usedERegs]
  · exact literal_write e α x v

private theorem overwrite (x : Loc) (v : Value) (w : World) :
    ((((w.setQ x true).setLoc x v).setQ x true).setLoc x v) =
      ((w.setQ x true).setLoc x v) := by
  unfold World.setLoc World.setQ
  congr 1 <;> funext y <;> by_cases h : x = y <;> simp [h]

private theorem literal_seq (es : List Event) (a b : Event) (α : ThreadId) (x : Loc) (v : Value)
    (cover : ∀ e, e ∈ es ↔ e = a ∨ e = b) :
    Seq (literalWrites es α x v) (literalWrites [a] α x v) (literalWrites [b] α x v) := by
  let P := literalWrites es α x v
  have restr (i d e : Event) :
      (d ∈ [i] ∧ e ∈ [i] ∧ P.dep d e) ↔ (literalWrites [i] α x v).dep d e := by
    simp only [literalWrites, ofNamed_dep, List.mem_singleton]
    by_cases hd : d = i <;> by_cases he : e = i <;> simp [hd, he, dep_irrefl]
  have lbl (i : Event) (hi : i ∈ es) :
      ∀ e ∈ [i], P.label e = (literalWrites [i] α x v).label e := by
    simp [P, literalWrites, ofNamed_label, hi]
  refine ⟨⟨?_, restr a, restr b⟩,
    ⟨lbl a ((cover a).mpr (.inl rfl)), lbl b ((cover b).mpr (.inr rfl))⟩,
    ?_, ?_, ?_, (literal_complete es α x v).wf, (literal_complete [a] α x v).wf⟩
  · intro e
    change e ∈ es ↔ e ∈ [a] ∨ e ∈ [b]
    simpa using cover e
  · intro e w
    change Formula.tt.Holds w ↔ (seqPre [a] [b] P.label P.dep
      (fun _ => .tt) (fun _ => .tt) (fun _ => writePT x (.val v) .tt) e).Holds w
    by_cases h : e = b <;> simp [seqPre, h, literal_eval]
  · intro D p w
    change (writePT x (.val v) .tt p).Holds w ↔
      (writePT x (.val v) .tt (writePT x (.val v) .tt p)).Holds w
    rw [literal_eval, literal_eval, literal_eval, overwrite]
  · intro w
    change Formula.tt.Holds w ↔ (Formula.tt.conj (writePT x (.val v) .tt .tt)).Holds w
    simp [literal_eval]

/-- §4.4. Two equal literal writes can coalesce into one occurrence. -/
theorem repeated_store_coalesces (e : Event) (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.seq (.write x .relaxed (.val v)) (.write x .relaxed (.val v)))
      (literalWrites [e] α x v) :=
  .seq (literal_store e α x v) (literal_store e α x v) (literal_seq [e] e e α x v (by simp))

/-- The same program also admits two distinct ordered writes. A single
WRITE cannot admit this model because both preconditions are true. -/
theorem repeated_store_separates (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.seq (.write x .relaxed (.val v)) (.write x .relaxed (.val v)))
      (literalWrites [0, 1] α x v) ∧
      ¬ Denotes α (.write x .relaxed (.val v)) (literalWrites [0, 1] α x v) := by
  refine ⟨.seq (literal_store 0 α x v) (literal_store 1 α x v)
    (literal_seq [0, 1] 0 1 α x v (by simp)), ?_⟩
  intro h
  cases h with
  | write hw =>
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
    have eq := hw.exclusive 0 (by simp [literalWrites, Model.ofNamed])
      1 (by simp [literalWrites, Model.ofNamed]) ⟨w, rfl⟩
    cases eq

end Silmaril.Proofs.Semantics.PwT
