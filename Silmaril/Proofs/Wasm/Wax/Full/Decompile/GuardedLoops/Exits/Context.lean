module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Dispatch

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Elab
open GuardedLoops.Source (Site LoopSites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store typedGet)

/-- Number of empty result vectors delivered to each inferred void block. -/
inductive Counts : Trail → List String → Type where
  | nil : Counts .base []
  | push {t ns} (x : String) (r : Nat) (u : Counts t ns) : Counts (.wrapped t) (x :: ns)
  | pad {t ns} (u : Counts t ns) : Counts (.bare t) ns

def collectedAt (x : String) (r : Nat) : LabelInfo :=
  ⟨some x, none, List.replicate r #[], r != 0⟩

def Counts.labels {t ns} : Counts t ns → List LabelInfo
  | .nil => [anon]
  | .push x r u => anon :: collectedAt x r :: u.labels
  | .pad u => anon :: u.labels

def Counts.record {t ns} : Counts t ns → Nat → Counts t ns
  | .nil, _ => .nil
  | .push x r u, 0 => .push x (r + 1) u
  | .push x r u, i + 1 => .push x r (u.record i)
  | .pad u, i => .pad (u.record i)

def scopedState (n : Nat) (ll : List LabelInfo) (ls : Slots.Bindings) : State :=
  { store := store n, locals := ls, labels := ll }

/-- Elaboration has one anonymous frame per while, before the generated if exists. -/
private theorem index {x ns i t} (h : Visible x ns i) (u : Counts t ns) :
    ∃ j r, u.labels.findIdx? (·.name == some x) = some j ∧
      u.labels[j]! = collectedAt x r ∧
      u.labels.set j (collectedAt x (r + 1)) = (u.record i).labels := by
  induction u generalizing i with
  | nil => cases h
  | pad _ ih =>
    obtain ⟨j, r, a, b, c⟩ := ih h
    exact ⟨j + 1, r, by simp [Counts.labels, anon, List.findIdx?_cons, a], b, congrArg (anon :: ·) c⟩
  | push y v w ih =>
    cases h with
    | here => exact ⟨1, v, by simp [Counts.labels, anon, collectedAt, List.findIdx?_cons], rfl, rfl⟩
    | there ne g =>
      obtain ⟨j, r, a, b, c⟩ := ih g
      refine ⟨j + 2, r, ?_, b, ?_⟩
      · simp [Counts.labels, anon, collectedAt, List.findIdx?_cons, ne, a]
      · exact congrArg (fun zs => anon :: collectedAt y v :: zs) c

theorem recordExit {x ns i t} (g : Visible x ns i) (u : Counts t ns) (z w : Loc)
    (h : Hooks) (e : ModuleEnv) (j : Nat) (ls : Slots.Bindings) :
    deliver h z ⟨x, w⟩ #[] e (scopedState j u.labels ls) =
      .ok ((), scopedState j (u.record i).labels ls) := by
  obtain ⟨_, r, pos, val, set⟩ := index g u
  unfold deliver findLabel
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, scopedState, pos, val, collectedAt]
  simpa [collectedAt, List.replicate_succ] using set

def typedBranch (x : String) (l : Site) (j : Nat) : TypedInstr :=
  .mk (.brIf ⟨x, l.left⟩ (typedGet "k" l.right (3 + j))) ⟨#[], l.whole⟩ {}

def typedBlock (x : String) (z : Site) (i : TypedInstr) : TypedInstr :=
  .mk (.block (some ⟨x, z.left⟩) ⟨[], []⟩ ⟨[i], z.right⟩) ⟨#[], z.whole⟩ {}

inductive Typed : List String → Tree → Nat → Nat → List TypedInstr → Prop where
  | step {ns} (j) : Typed ns .step j j []
  | exit {ns i x} (z j) : Visible x ns i → Typed ns (.exit i) j (j + 1) [typedBranch x z j]
  | before {ns i x p j b ts} (z) : Visible x ns i → Typed ns p (j + 1) b ts →
      Typed ns (.before i p) j b (typedBranch x z j :: ts)
  | op (a z) {ns p j b ts} : Typed ns p (j + Slots.cost a) b ts →
      Typed ns (.op a p) j b (Slots.typed j (a, z) :: ts)
  | nest {ns q p j a b is ts} (x z l) :
      Typed (x :: ns) q (j + 1) a is → Typed ns p (a + 2) b ts →
      Typed ns (.nest q p) j b (typedBlock x z (typedLoop (3 + j) a is l) :: ts)
  | bare {ns q p j a b is ts} (l) :
      Typed ns q (j + 1) a is → Typed ns p (a + 2) b ts →
      Typed ns (.bare q p) j b (typedLoop (3 + j) a is l :: ts)

theorem Typed.grows {ns p j b ts} (h : Typed ns p j b ts) : j ≤ b := by
  induction h <;> omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
