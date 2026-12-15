module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Names
import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Resolve

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open GuardedLoops.Slots (ref pair start)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (space)
open Resolve Target

theorem resolveArm {t ns c x p ts} (h : Printed ns c x p ts) {r : Nat} (bound : Within r c p.layout)
    (env : Env) (locals : env.locals = space r) (ls : Labels) (u : TypeUses)
    (ctx : Stack t ns ls) (back : ls.idxOf? (some x) = some 1) :
    (instrs env ls ts).run u = .ok (numericAt t c p, u) := by
  have get (i : Nat) (hi : i < 2 + r) : env.locals.resolve "local" (ref i) = .ok i := by
    rw [locals]; exact Slots.atSlot _ _ hi
  have k : env.locals.resolve "local" (.id "k") = .ok 1 := get 1 (by omega)
  induction h generalizing t ls with
  | step =>
    simp [numericAt, updateOnly, tailText, stepCode, instrs, instr, plain,
      get _ bound.active, k, label, back, StateT.run_bind, lift, ok_bind]
    rfl
  | exit _ _ g =>
    have ex := stackDepth ctx g
    simp [numericAt, terminal, tailText, stepCode, instrs, instr, plain,
      get _ bound.active, k, label, ex, back, StateT.run_bind, lift, ok_bind]
    rfl
  | before g _ ih =>
    simp [numericAt, instrs, instr, plain, k, label, stackDepth ctx g, pure, Except.pure, ih bound ls ctx back,
      StateT.run_bind, lift, ok_bind]
    rfl
  | op a h ih =>
    simp [numericAt, pair, instrs, instr, plain, get _ bound.pair.1, get _ bound.pair.2,
      ih bound.op ls ctx back, StateT.run_bind, lift, ok_bind]
  | @nest ns c x y name q p is ts hy g h iq ip =>
    have e := Stack.wrapped name y hy ctx
    have b : (none :: some y :: some name :: ls).idxOf? (some y) = some 1 := Lower.Labels.back_edge ..
    simp [numericAt, scopedLoop, enclose, around, wrap, instrs, instr, plain, blockType, normBlockType,
      get _ bound.active, iq bound.inner _ e b, ip bound.rest ls ctx back, StateT.run_bind, lift, ok_bind]
  | @bare ns c x y q p is ts hy g h iq ip =>
    have e := Stack.bare y hy ctx
    have b := Lower.Labels.back_edge y ls
    simp [numericAt, around, wrap, instrs, instr, plain, blockType, normBlockType,
      get _ bound.active, iq bound.inner _ e b, ip bound.rest ls ctx back, StateT.run_bind, lift, ok_bind]

theorem slots {w : Root} {nm p x ts} (h : Printed (w.names nm) start x p ts) (hx : x ∉ w.names nm)
    (env : Env) (locals : env.locals = space (count p.layout)) (ls : Labels) (u : TypeUses) :
    (instrs env ls (printedCode nm x ts w)).run u = .ok (codeOf p w, u) := by
  have n : env.locals.resolve "local" (.id "n") = .ok 0 := by
    rw [locals]; exact Slots.atSlot _ 0 (by omega)
  have k : env.locals.resolve "local" (.id "k") = .ok 1 := by
    rw [locals]; exact Slots.atSlot _ 1 (by omega)
  let outer := (w.names nm).map some ++ ls
  have e : Frames (w.names nm) (none :: some x :: outer) := by
    cases w
    · exact Frames.push nm x hx (.nil ls)
    · exact .nil _
  have a := resolveArm h (whole p.layout) env locals _ u (.base e) (Lower.Labels.back_edge x outer)
  cases w <;> simp only [outer, Root.names, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at a
  all_goals
    simp [codeOf, printedCode, scopedLoop, enclose, around, wrap, instrs, instr, plain, blockType, normBlockType,
      show ref 0 = .id "n" from rfl, n, k, StateT.run_bind, lift, ok_bind, a]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
