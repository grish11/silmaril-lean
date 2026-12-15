module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Post
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.ResolveBody
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Names

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

section

open Target SugarExpand
open GuardedLoops.Slots (pair)

private theorem inner {ns p c x ts} (h : Printed ns c x p ts) :
    checkInstrs ts = .ok () ∧ instrs ts = ts := by
  induction h <;> simp_all [scopedLoop, pair, around, tailText, stepCode, instrs, instr,
    checkInstrs, checkInstr, bind, Except.bind] <;> rfl

theorem sugar {w : Root} {nm p c x ts} (h : Printed (w.names nm) c x p ts) :
    checkInstrs (printedCode nm x ts w) = .ok () ∧ instrs (printedCode nm x ts w) = printedCode nm x ts w := by
  obtain ⟨hc, he⟩ := inner h
  cases w <;> simp [printedCode, scopedLoop, around, hc, he, instrs, instr, checkInstrs, checkInstr]

private theorem detach (t : Trail) (p : Tree) (c : GuardedLoops.Slots.Cursor) (i : Nat) :
    ∃ j, detachList (numericAt t c p) i = (numericAt t c p, j, []) := by
  induction p generalizing t c i with
  | step => simp [numericAt, updateOnly, detachList, detachInstr]
  | exit => simp [numericAt, terminal, detachList, detachInstr]
  | before d p ih =>
    obtain ⟨j, h⟩ := ih t c (i + 1 + 1)
    simp [numericAt, detachList, detachInstr, h]
  | op a p ih =>
    obtain ⟨j, h⟩ := ih t (GuardedLoops.Slots.advance c a) (i + 1 + 1)
    simp [numericAt, pair, detachList, detachInstr, h]
  | nest q p iq ip =>
    obtain ⟨j, h⟩ := iq (.wrapped t) c (i + 1 + 1 + 1 + 1)
    obtain ⟨k, g⟩ := ip t (GuardedLoops.Slots.leave c (finish c q.layout)) j
    simp [numericAt, enclose, wrap, detachList, detachInstr, h, g]
  | bare q p iq ip =>
    obtain ⟨j, h⟩ := iq (.bare t) c (i + 1 + 1 + 1)
    obtain ⟨k, g⟩ := ip t (GuardedLoops.Slots.leave c (finish c q.layout)) j
    simp [numericAt, wrap, detachList, detachInstr, h, g]

theorem noHints (p : Tree) (w : Root) : detachHints (codeOf p w) = (codeOf p w, []) := by
  obtain ⟨j, h⟩ := detach .base p GuardedLoops.Slots.start (3 + w.arity)
  cases w <;> simp only [Root.arity, Nat.reduceAdd] at h
  all_goals simp [codeOf, enclose, wrap, detachHints, detachList, detachInstr, h]

end

open GuardedLoops.Slots (start decls localNames)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (space)
open Resolve

private theorem labels (nm x ts w) : ∃ first more, labelNames (printedCode nm x ts w) = (0, first) :: more := by
  cases w <;> simp [labelNames, printedCode, scopedLoop, around, Target.preorderList, Target.Instr.preorder]

attribute [local cbv_opaque] printedCode codeOf Tree.layout SugarExpand.checkInstrs SugarExpand.instrs
  refFuncs instrs Target.detachHints labelNames decls GuardedLoops.count localNames space
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem resolveTree {w : Root} {nm xs x ts} (h : Printed (w.names nm) start x xs ts) (hx : x ∉ w.names nm) :
    Resolve.module_ {} (printedModule xs nm x ts w) = .ok (resolved xs nm x ts w) := by
  obtain ⟨hc, he⟩ := sugar h
  have hr := (refs h).2.2
  obtain ⟨_, more, hl⟩ := labels nm x ts w
  cbv
  erw [hc]
  cbv
  erw [he]
  cbv
  erw [hr]
  cbv
  have ht := Slots.localTypes (GuardedLoops.count xs.layout) { funcs := #[some "f"] }
  conv at ht => lhs; cbv
  erw [ht]
  cbv
  have sp := Slots.space_eq (GuardedLoops.count xs.layout)
  conv at sp => lhs; cbv
  erw [sp]
  have hb := slots h hx { funcs := #[some "f"], locals := space (GuardedLoops.count xs.layout) } rfl []
  unfold StateT.run at hb
  erw [hb]
  cbv
  erw [noHints, hl]
  have hn := Slots.localsNamed (GuardedLoops.count xs.layout)
  rw [← Slots.space_eq] at hn
  conv at hn => lhs; cbv
  cbv
  erw [hn]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
