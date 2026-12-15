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

theorem sugar {nm p c x ts} (h : Printed [nm] c x p ts) :
    checkInstrs (printedCode nm x ts) = .ok () ∧ instrs (printedCode nm x ts) = printedCode nm x ts := by
  obtain ⟨hc, he⟩ := inner h
  simp [printedCode, scopedLoop, around, hc, he, instrs, instr, checkInstrs, checkInstr]

private theorem detach (p : Tree) (c : GuardedLoops.Slots.Cursor) (i : Nat) :
    ∃ j, detachList (numeric c p) i = (numeric c p, j, []) := by
  induction p generalizing c i with
  | exit => simp [numeric, terminal, detachList, detachInstr]
  | op a p ih =>
    obtain ⟨j, h⟩ := ih (GuardedLoops.Slots.advance c a) (i + 1 + 1)
    simp [numeric, pair, detachList, detachInstr, h]
  | nest q p iq ip =>
    obtain ⟨j, h⟩ := iq c (i + 1 + 1 + 1 + 1)
    obtain ⟨k, g⟩ := ip (GuardedLoops.Slots.leave c (finish c q.layout)) j
    simp [numeric, enclose, wrap, detachList, detachInstr, h, g]

theorem noHints (p : Tree) : detachHints (codeOf p) = (codeOf p, []) := by
  obtain ⟨j, h⟩ := detach p GuardedLoops.Slots.start 4
  simp [codeOf, enclose, wrap, detachHints, detachList, detachInstr, h]

end

open GuardedLoops.Slots (start decls localNames)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (space)
open Resolve

private theorem labels (nm x ts) : ∃ more, labelNames (printedCode nm x ts) = (0, nm) :: more := by
  simp [labelNames, printedCode, scopedLoop, Target.preorderList, Target.Instr.preorder]

attribute [local cbv_opaque] printedCode codeOf Tree.layout SugarExpand.checkInstrs SugarExpand.instrs
  refFuncs instrs Target.detachHints labelNames decls GuardedLoops.count localNames space
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem resolveTree {nm xs x ts} (h : Printed [nm] start x xs ts) (hx : x ∉ [nm]) :
    Resolve.module_ {} (printedModule xs nm x ts) = .ok (resolved xs nm x ts) := by
  obtain ⟨hc, he⟩ := sugar h
  have hr := (refs h).2.2
  obtain ⟨more, hl⟩ := labels nm x ts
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
