module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Source
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open GuardedLoops.Source
open Parse Fragment.ParseGrammar.Proofs.GL Param.StmtListParse

theorem stop {ts : Array LToken} {i k p z : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = u :: r) (hu : u = .semi ∨ u = .rparen ∨ u = .colon)
    (e : Instr Loc) :
    frun (exprTail ts (k + 1) p false z e .plain) i = .ok ((e, .plain), i) := by
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h rfl
  have hr : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by simp [Std.Legacy.Range.size]
  rw [exprTail]
  simp only [frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hr, List.range'_succ,
    frun_forIn_cons, hp, ht]
  rcases hu with rfl | rfl | rfl <;> rfl

theorem getCursor {ts : Array LToken} {i k p : Nat} {x : String} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .ident x :: u :: r) (hu : u = .semi ∨ u = .rparen ∨ u = .colon) :
    ∃ l, frun (expr ts (k + 2) p false) i = .ok ((readLocal x l, .plain), i + 1) := by
  obtain ⟨z, hz⟩ := frun_startPos ts i
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨l, hl⟩ := frun_ident h
  have ho : frun (operand ts (k + 1)) i = .ok ((readLocal x l, .plain), i + 1) := by
    rw [operand]
    simp only [frun_bind, hz, hp, ht, hl, frun_peek (fdrop_succ h)]
    rcases hu with rfl | rfl | rfl <;> rfl
  exact ⟨l, by simp only [expr, frun_bind, hz, ho, stop (fdrop_succ h) hu]⟩

theorem moveCursor {ts : Array LToken} {i k : Nat} (a : Move) {r : List Token}
    (h : (KL ts).drop i = kinds a ++ r) :
    ∃ l, frun (statement ts (k + 3)) i = .ok (assignment (a, l), i + 3) ∧
      frun (accept ts .semi) (i + 3) = .ok (true, i + 4) := by
  change (KL ts).drop i = .ident _ :: .equal :: .ident _ :: .semi :: r at h
  have hy := fdrop_succ (fdrop_succ h)
  obtain ⟨y, hy'⟩ := getCursor (k := k) (p := 0) hy (.inl rfl)
  obtain ⟨x, l, he⟩ := statement_set h hy'
  exact ⟨⟨x, y, l⟩, he, frun_accept_yes (fdrop_succ hy)⟩

theorem exitCursor {ts : Array LToken} {i k : Nat} {r : List Token}
    (h : (KL ts).drop i = .brIf :: .quote :: .ident "e" :: .ident "k" :: .semi :: r) :
    ∃ l, frun (statement ts (k + 6)) i = .ok (branch l, i + 4) := by
  obtain ⟨z, hz⟩ := frun_startPos ts i
  obtain ⟨_, hp, ht⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨x, hx⟩ := Param.LabelBlockParse.label_of (l := "e") (fdrop_succ h) rfl
  have h3 := fdrop_succ (fdrop_succ (fdrop_succ h))
  obtain ⟨y, hy⟩ := getCursor (k := k) (p := 1) h3 (.inl rfl)
  obtain ⟨l, hl⟩ := frun_spanFrom ts z (i + 4)
  have ho : frun (operand ts (k + 3)) i = .ok ((branch ⟨x, y, l⟩, .plain), i + 4) := by
    rw [operand]
    simp only [frun_bind, hz, hp, ht, ha, hx, hy, hl, frun_pure, branch]
  refine ⟨⟨x, y, l⟩, ?_⟩
  have he : frun (expr ts (k + 4) 0 false) i = .ok ((branch ⟨x, y, l⟩, .plain), i + 4) := by
    rw [expr]
    simp only [frun_bind, hz, ho, stop (fdrop_succ h3) (.inl rfl)]
  rw [statement]
  simp only [frun_bind, hz, hp, ht, frun_peek2 h, plainStatement, he, frun_pure]

theorem declaration {ts : Array LToken} {i k : Nat} {r : List Token}
    (h : (KL ts).drop i = introKinds ++ r) :
    ∃ b, frun (statement ts (k + 6)) i = .ok (binding b, i + 6) ∧
      (KL ts).drop (i + 6) = .semi :: r := by
  simp only [introKinds, List.cons_append, List.nil_append] at h
  have h5 := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h))))
  obtain ⟨v, hv⟩ := Source.getCursor (k := k + 3) (p := 0) h5 (.inl rfl)
  obtain ⟨x, z, hb⟩ := statement_let_typed (T := .i32) h hv
  exact ⟨⟨x, v, z⟩, hb, fdrop_succ h5⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source
