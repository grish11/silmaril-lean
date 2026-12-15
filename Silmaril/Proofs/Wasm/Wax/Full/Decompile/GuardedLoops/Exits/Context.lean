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
inductive Counts : List String → Type where
  | nil : Counts []
  | push {ns} (x : String) (r : Nat) (u : Counts ns) : Counts (x :: ns)

def collectedAt (x : String) (r : Nat) : LabelInfo :=
  ⟨some x, none, List.replicate r #[], r != 0⟩

def Counts.labels : {ns : List String} → Counts ns → List LabelInfo
  | _, .nil => [anon]
  | _, .push x r u => anon :: collectedAt x r :: u.labels

def Counts.record : {ns : List String} → Counts ns → Nat → Counts ns
  | _, .nil, _ => .nil
  | _, .push x r u, 0 => .push x (r + 1) u
  | _, .push x r u, i + 1 => .push x r (u.record i)

def scopedState (n : Nat) (ll : List LabelInfo) (ls : Slots.Bindings) : State :=
  { store := store n, locals := ls, labels := ll }

private theorem index {x ns i} (h : Visible x ns i) (u : Counts ns) :
    ∃ r, u.labels.findIdx? (·.name == some x) = some (2 * i + 1) ∧
      u.labels[2 * i + 1]! = collectedAt x r ∧
      u.labels.set (2 * i + 1) (collectedAt x (r + 1)) = (u.record i).labels := by
  induction h with
  | here =>
    cases u with
    | push _ r _ => exact ⟨r, by simp [Counts.labels, anon, collectedAt, List.findIdx?_cons], rfl, rfl⟩
  | @there ns i y ne g ih =>
    cases u with
    | push _ v w =>
      obtain ⟨r, a, b, c⟩ := ih w
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
      refine ⟨r, ?_, b, ?_⟩
      · simp [Counts.labels, anon, collectedAt, List.findIdx?_cons, ne, a]
      · exact congrArg (fun zs => anon :: collectedAt y v :: zs) c

theorem recordExit {x ns i} (g : Visible x ns i) (u : Counts ns) (z w : Loc)
    (h : Hooks) (e : ModuleEnv) (j : Nat) (ls : Slots.Bindings) :
    deliver h z ⟨x, w⟩ #[] e (scopedState j u.labels ls) =
      .ok ((), scopedState j (u.record i).labels ls) := by
  obtain ⟨r, pos, val, set⟩ := index g u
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
  | exit {ns i x} (z j) : Visible x ns i → Typed ns (.exit i) j (j + 1) [typedBranch x z j]
  | op (a z) {ns p j b ts} : Typed ns p (j + Slots.cost a) b ts →
      Typed ns (.op a p) j b (Slots.typed j (a, z) :: ts)
  | nest {ns q p j a b is ts} (x z l) :
      Typed (x :: ns) q (j + 1) a is → Typed ns p (a + 2) b ts →
      Typed ns (.nest q p) j b (typedBlock x z (typedLoop (3 + j) a is l) :: ts)

theorem Typed.grows {ns p j b ts} (h : Typed ns p j b ts) : j < b := by
  induction h <;> omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
