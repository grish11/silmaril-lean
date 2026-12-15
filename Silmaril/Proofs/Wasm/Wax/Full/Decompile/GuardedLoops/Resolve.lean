module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Names
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Post

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

section

open GuardedLoops.Slots (ref pair start)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (space)
open Resolve Target

private theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem lift (i : BInstr) (t : TypeUses) : (instr.lift (.ok i)).run t = .ok (i, t) := rfl

theorem levels {ls : Labels} {d : Nat} (ex : ls.idxOf? (some "e") = some d)
    {x : String} (hx : x ≠ "e") :
    (none :: some x :: ls).idxOf? (some "e") = some (d + 2) ∧
      (none :: some x :: ls).idxOf? (some x) = some 1 := by
  simp [List.idxOf?_cons, hx, ex]

theorem resolveArm {c x p ts} (h : TextArm c x p ts) {r : Nat} (bound : Within r c p)
    (env : Env) (locals : env.locals = space r) (ls : Labels) (u : TypeUses) {d : Nat}
    (ex : ls.idxOf? (some "e") = some d) (back : ls.idxOf? (some x) = some 1) :
    (instrs env ls ts).run u = .ok (arm c d p, u) := by
  have get (i : Nat) (hi : i < 2 + r) : env.locals.resolve "local" (ref i) = .ok i := by
    rw [locals]; exact Slots.atSlot _ _ hi
  have k : env.locals.resolve "local" (.id "k") = .ok 1 := get 1 (by omega)
  induction h generalizing ls d with
  | exit =>
    simp [arm, terminal, tailText, stepCode, instrs, instr, plain,
      get _ bound.active, k, label, ex, back, StateT.run_bind, lift, ok_bind]
    rfl
  | op a h ih =>
    simp [arm, pair, instrs, instr, plain, get _ bound.pair.1, get _ bound.pair.2,
      ih bound.op ls ex back, StateT.run_bind, lift, ok_bind]
  | child hx g h iq ip =>
    obtain ⟨e, b⟩ := levels ex hx
    simp [arm, around, wrap, instrs, instr, plain, blockType, normBlockType,
      get _ bound.active, iq bound.inner _ e b, ip bound.rest ls ex back, StateT.run_bind, lift, ok_bind]

theorem slots {p x ts} (h : TextArm start x p ts) (hx : x ≠ "e")
    (env : Env) (locals : env.locals = space (count p)) (ls : Labels) (u : TypeUses) :
    (instrs env ls (textCode x ts)).run u = .ok (GuardedLoops.code p, u) := by
  have n : env.locals.resolve "local" (.id "n") = .ok 0 := by
    rw [locals]; exact Slots.atSlot _ 0 (by omega)
  have k : env.locals.resolve "local" (.id "k") = .ok 1 := by
    rw [locals]; exact Slots.atSlot _ 1 (by omega)
  obtain ⟨e, b⟩ := levels (ls := some "e" :: ls) (d := 0) (by simp [List.idxOf?_cons]) hx
  have a := resolveArm h (whole p) env locals _ u e b
  simp [textCode, GuardedLoops.code, around, wrap, instrs, instr, plain, blockType, normBlockType,
    show ref 0 = .id "n" from rfl, n, k, StateT.run_bind, lift, ok_bind, a]

end

section

open Target SugarExpand
open GuardedLoops.Slots (pair)

private theorem inner {p c x ts} (h : TextArm c x p ts) :
    checkInstrs ts = .ok () ∧ instrs ts = ts := by
  induction h <;> simp_all [pair, around, tailText, stepCode, instrs, instr,
    checkInstrs, checkInstr, bind, Except.bind] <;> rfl

theorem sugar {p c x ts} (h : TextArm c x p ts) :
    checkInstrs (textCode x ts) = .ok () ∧ instrs (textCode x ts) = textCode x ts := by
  obtain ⟨hc, he⟩ := inner h
  simp [textCode, around, hc, he, instrs, instr, checkInstrs, checkInstr]

private theorem detach (p : Plan) (c : GuardedLoops.Slots.Cursor) (d i : Nat) :
    ∃ j, detachList (arm c d p) i = (arm c d p, j, []) := by
  induction p generalizing c d i with
  | exit => simp [arm, terminal, detachList, detachInstr]
  | op a p ih =>
    obtain ⟨j, h⟩ := ih (GuardedLoops.Slots.advance c a) d (i + 1 + 1)
    simp [arm, pair, detachList, detachInstr, h]
  | child q p iq ip =>
    obtain ⟨j, h⟩ := iq c (d + 2) (i + 1 + 1 + 1)
    obtain ⟨k, g⟩ := ip (GuardedLoops.Slots.leave c (finish c q)) d j
    simp [arm, wrap, detachList, detachInstr, h, g]

theorem noHints (p : Plan) : detachHints (GuardedLoops.code p) = (GuardedLoops.code p, []) := by
  obtain ⟨j, h⟩ := detach p GuardedLoops.Slots.start 2 4
  simp [GuardedLoops.code, wrap, detachHints, detachList, detachInstr, h]

end

open GuardedLoops.Slots (start decls localNames)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (space)
open Resolve

private theorem labels (x ts) : ∃ more, labelNames (textCode x ts) = (0, "e") :: more := by
  simp [labelNames, textCode, Target.preorderList, Target.Instr.preorder]

attribute [local cbv_opaque] textCode GuardedLoops.code SugarExpand.checkInstrs SugarExpand.instrs
  refFuncs instrs Target.detachHints labelNames decls GuardedLoops.count localNames space
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem resolve {xs x ts} (h : TextArm start x xs ts) (hx : x ≠ "e") :
    Resolve.module_ {} (textModule xs x ts) = .ok (output xs x ts) := by
  obtain ⟨hc, he⟩ := sugar h
  have hr := (refs h).2.2
  obtain ⟨more, hl⟩ := labels x ts
  cbv
  erw [hc]
  cbv
  erw [he]
  cbv
  erw [hr]
  cbv
  have ht := Slots.localTypes (GuardedLoops.count xs) { funcs := #[some "f"] }
  conv at ht => lhs; cbv
  erw [ht]
  cbv
  have sp := Slots.space_eq (GuardedLoops.count xs)
  conv at sp => lhs; cbv
  erw [sp]
  have hb := slots h hx { funcs := #[some "f"], locals := space (GuardedLoops.count xs) } rfl []
  unfold StateT.run at hb
  erw [hb]
  cbv
  erw [noHints, hl]
  have hn := Slots.localsNamed (GuardedLoops.count xs)
  rw [← Slots.space_eq] at hn
  conv at hn => lhs; cbv
  cbv
  erw [hn]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
