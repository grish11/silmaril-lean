module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Cells

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open Elab

-- In this sequence every statement preserves an empty, non-polymorphic stack.
structure Simple (i : Instr Loc) (t : TypedInstr) : Prop where
  count : countHoles i = 0
  args : statementArgs 0 i.desc = 0
  inline_ : inlineStatement i.desc = false
  after : stackAfter i.desc t.info.cells true #[] false = (#[], false)

structure Ready (s : State) : Prop where
  reach : s.reachable = true
  holes : s.holes = []
  args : s.blockArgs = #[]
  init : s.uninit = []

-- Binding changes the local scope. Keep both actual states throughout the trace.
inductive Run (r : Instr Loc → ElabM TypedInstr) (e : ModuleEnv) :
    List (Instr Loc) → State → List TypedInstr → State → Prop
  | nil {s} : Run r e [] s [] s
  | cons {i t is ts a b c} : Simple i t → Ready b → r i e a = .ok (t, b) →
      Run r e is b ts c → Run r e (i :: is) a (t :: ts) c

private abbrev Acc := Array TypedInstr × Array Cell × Bool

private theorem iterate {f : Instr Loc × Nat → Acc → ElabM (ForInStep Acc)}
    {r e is a ts c} (run : Run r e is a ts c) (ha : Ready a)
    (hf : ∀ i t a b m (out : Array TypedInstr), Simple i t → Ready a → Ready b →
      r i e a = .ok (t, b) → f (i, m) (out, #[], false) e a = .ok (.yield (out.push t, #[], false), b))
    (m : Nat) (out : Array TypedInstr) :
    forIn (is.zipIdx m) (out, #[], false) f e a = .ok ((out ++ ts.toArray, #[], false), c) := by
  induction run generalizing m out with
  | nil => simp; rfl
  | cons hi hb he _ ih =>
    simp only [List.zipIdx_cons, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hf _ _ _ _ m out hi ha hb he]
    simp only
    rw [ih hb]
    simp

theorem sequenced {r e is a ts c} (run : Run r e is a ts c) (ha : Ready a) (hc : Ready c) :
    seqWith r is none {} e a = .ok ((ts, #[], true), { c with locals := a.locals, seqUninit := [] }) := by
  unfold seqWith
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure]
  have start : { a with reachable := true } = a := by rw [← ha.reach]
  rw [start, iterate run ha ?hf 0 #[]]
  · simp [ha.holes, ha.init, hc.holes, hc.init, hc.args]
  case hf =>
    intro i t a b m out hi h₁ h₂ he
    simp only [hi.count, Array.size_empty, hi.args, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte,
      hi.inline_, Bool.false_eq_true, List.zip_nil_right, Bool.not_false]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, StateT.get, StateT.modifyGet, pure, Except.pure]
    have same : { a with reachable := true, holes := [], blockArgs := #[] } = a := by
      rw [← h₁.reach, ← h₁.holes, ← h₁.args]
    erw [same, he]
    simp [h₂.holes, h₂.args, h₂.reach, hi.after, StateT.get, bind, ReaderT.bind, StateT.bind, Except.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source
