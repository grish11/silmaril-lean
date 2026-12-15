module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Trace

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open Elab
open GuardedLoops.Source (LoopSites)

def cfg := configWith [("f", "<func:f>", false)] false

inductive Mode where
  | dispatch (n : Nat)
  | fallback (n : Nat)

def Mode.run : Mode → Instr Loc → ElabM TypedInstr
  | .dispatch n => elabAt cfg n
  | .fallback n => elabFuel cfg n

def Mode.check : Mode → IValType → Instr Loc → ElabM TypedInstr
  | .dispatch n => elabCheckedAt cfg n
  | .fallback n => elabCheckedFuel cfg n

def Mode.enough (m : Mode) (d : Nat) : Prop :=
  match m with
  | .dispatch _ => True
  | .fallback n => d + 4 ≤ n

theorem Mode.less {m : Mode} {d e} (h : m.enough d) (le : e ≤ d) : m.enough e := by
  cases m <;> simp_all [enough]; omega

theorem Mode.split {m : Mode} {i d} (h : m.enough (d + 1)) (lim : d < nestDepth i) :
    ∃ u : Mode, u.enough d ∧ m.run i = elabDescWith cfg u.run u.check i := by
  cases m with
  | dispatch n =>
    cases n with
    | zero =>
      refine ⟨.fallback (4 * nestDepth i + 1), by unfold enough; omega, ?_⟩
      simp only [run, check, elabAt, elabBudget, elabFuel]
    | succ n => exact ⟨.dispatch n, trivial, by simp only [run, check, elabAt]⟩
  | fallback n =>
    cases n with
    | zero => simp [enough] at h
    | succ n => exact ⟨.fallback n, by simp only [enough] at *; omega, by simp only [run, check, elabFuel]⟩

theorem loopDepth (bs : List (Instr Loc)) (l : LoopSites) : listDepth bs < nestDepth (loop bs l) := by
  simp only [loop, Parse.mkI, Instr.ofDesc, nestDepth, descDepth, blockDepth]
  omega

theorem bodyDepth {p bs} (h : Body p bs) : depth p ≤ listDepth bs := by
  induction h with
  | exit => exact Nat.zero_le _
  | op => simp only [depth, listDepth]; omega
  | @child l q p is bs hq hp iq ip =>
    have := loopDepth is l
    simp only [depth, listDepth]; omega

open Elab
open GuardedLoops.Source (Site LoopSites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source
  (store typedExit typedStep typedGet)

def anon : LabelInfo := ⟨none, some #[], [], false⟩
def collected (r : Nat) : LabelInfo := ⟨some "e", none, List.replicate r #[], r != 0⟩
def stack (k r : Nat) : List LabelInfo :=
  List.replicate k anon ++ [collected r, anon]

def state (j k r : Nat) (ls : Slots.Bindings) : State :=
  { store := store j, locals := ls, labels := stack k r }

def typedLoop (g b : Nat) (ts : List TypedInstr) (l : LoopSites) : TypedInstr :=
  .mk (.while_ none (typedGet "n" l.guard g)
      (some (typedStep l.step l.operator b)) ⟨ts, l.body⟩) ⟨#[], l.loop⟩ {}

inductive Aligned : Plan → Nat → Nat → List TypedInstr → Prop where
  | exit (z j) : Aligned .exit j (j + 1) [typedExit z j]
  | op (a z) {p j b ts} : Aligned p (j + Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots.cost a) b ts →
      Aligned (.op a p) j b (Slots.typed j (a, z) :: ts)
  | child (l) {q p j a b is ts} : Aligned q (j + 1) a is → Aligned p (a + 2) b ts →
      Aligned (.child q p) j b (typedLoop (3 + j) a is l :: ts)

theorem Aligned.grows {p j b ts} (h : Aligned p j b ts) : j < b := by
  induction h <;> omega

theorem delivered (z w : Loc) (k r : Nat) (h : Hooks) (e : ModuleEnv) (j : Nat) (ls : Slots.Bindings) :
    deliver h z ⟨"e", w⟩ #[] e (state j k r ls) = .ok ((), state j k (r + 1) ls) := by
  have pos : (stack k r).findIdx? (·.name == some "e") = some k := by
    induction k <;> simp_all [stack, collected, anon, List.replicate_succ, List.findIdx?_cons]
  have val : (stack k r)[k]! = collected r := by simp [stack]
  have set : (stack k r).set k (collected (r + 1)) = stack k (r + 1) := by
    induction k <;> simp_all [stack, List.replicate_succ]
  unfold deliver findLabel
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, state, pos, val, collected]
  simpa [collected, List.replicate_succ] using set

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
