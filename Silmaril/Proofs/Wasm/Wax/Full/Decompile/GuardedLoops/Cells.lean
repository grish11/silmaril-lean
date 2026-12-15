module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Source
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Source

open GuardedLoops.Source
open Elab

def store (j : Nat) : Store := { nodes := Array.replicate j (.root (.valtype i32)) }

theorem addCell (j : Nat) : (store j).make (.valtype i32) = (j, store (j + 1)) := by
  simp [Store.make, store, Array.replicate_succ]

theorem cell {i j : Nat} (h : i < j) : (store j).get i = .valtype i32 := by
  have hv : (store j).nodes[i]? = some (.root (.valtype i32)) := by simp [store, h]
  cases j with
  | zero => omega
  | succ j =>
    unfold Store.get Store.find
    rw [show (store (j + 1)).nodes.size = j + 1 by simp [store], Store.find.go, hv]
    simp [hv]

def typedGet (x : String) (l : Loc) (c : Nat) : TypedInstr :=
  .mk (.get ⟨x, l⟩) ⟨#[c], l⟩ {}

def typedMove (m : Marked) (j : Nat) : TypedInstr :=
  .mk (.set ⟨dest m.1, m.2.left⟩ none (typedGet (rhs m.1) m.2.right (3 + j))) ⟨#[], m.2.whole⟩ {}

def typedExit (l : Site) (j : Nat) : TypedInstr :=
  .mk (.brIf ⟨"e", l.left⟩ (typedGet "k" l.right (3 + j))) ⟨#[], l.whole⟩ {}

def typedStep (l : Site) (o : Loc) (j : Nat) : TypedInstr :=
  .mk (.set ⟨"n", l.left⟩ (some ⟨.sub, o⟩)
    (typedGet "k" l.right (3 + j))) ⟨#[], l.whole⟩ {}

def entry (l : Sites) : Elab.State :=
  { store := { nodes := #[.root (.valtype Elab.i32), .root (.valtype Elab.i32)] }
    locals := [("k", ⟨1, l.k⟩), ("n", ⟨0, l.n⟩)]
    labels := [⟨some "e", none, [], false⟩, ⟨none, some #[], [], false⟩] }

attribute [local cbv_opaque] store Nat.add Store.make Store.get
set_option maxRecDepth 8192

private theorem latest (j : Nat) : (store (j + 1)).get j = .valtype i32 := cell (by omega)

def outside (l : Sites) (j : Nat) : State :=
  { store := store (3 + j), locals := (entry l).locals, labels := [⟨none, some #[], [], false⟩] }

theorem afterOne (z : Site) (l : Sites) (j : Nat) (e : ModuleEnv) :
    elabWith (configWith [("f", "<func:f>", false)] false) (assignment (.k, z)) e (outside l j) =
      .ok (typedMove (.k, z) j, outside l (j + 1)) := by
  have h₀ : (store (3 + j)).get 0 = .valtype i32 := cell (by omega)
  have h₁ : (store (3 + j)).get 1 = .valtype i32 := cell (by omega)
  repeat' (cbv; first | erw [h₀] | erw [h₁] | erw [addCell] | erw [latest])
  cbv

end Source

namespace Slots

open GuardedLoops.Slots Elab
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (typedMove)

def initializer (z : Source.Site) (cell : Nat) : TypedInstr :=
  let rhs : TypedInstr := .mk (.get ⟨"n", z.right⟩) ⟨#[cell], z.right⟩ {}
  .mk (.let_ [(some ⟨"n", z.left⟩, some .i32)] (some rhs)) ⟨#[], z.whole⟩ {}

def cost : Op → Nat | .bind => 2 | _ => 1

abbrev Bindings := List (String × LocalInfo)

structure Live (ls : Bindings) (j : Nat) : Prop where
  n : ∃ b, ls.lookup "n" = some b ∧ b.cell < 3 + j
  k : ∃ b, ls.lookup "k" = some b ∧ b.cell < 3 + j

def push (ls : Bindings) (j : Nat) : LocatedOp → Bindings
  | (.bind, b) => ("n", ⟨3 + j + 1, b.left⟩) :: ls
  | _ => ls

def typed (j : Nat) : LocatedOp → TypedInstr
  | (.bind, b) => initializer b (3 + j)
  | (.n, z) => typedMove (.n, z) j
  | (.k, z) => typedMove (.k, z) j

theorem liveMore {ls j} (h : Live ls j) (r : Nat) : Live ls (j + r) := by
  obtain ⟨⟨a, ha, ia⟩, ⟨b, hb, ib⟩⟩ := h
  exact ⟨⟨a, ha, Nat.lt_of_lt_of_le ia (by omega)⟩, ⟨b, hb, Nat.lt_of_lt_of_le ib (by omega)⟩⟩

theorem livePush {ls j} (h : Live ls j) (m : LocatedOp) : Live (push ls j m) (j + cost m.1) := by
  rcases m with ⟨_ | _ | _, z⟩
  · obtain ⟨b, hb, ib⟩ := h.k
    exact ⟨⟨_, rfl, Nat.lt_succ_self _⟩, ⟨b, hb, Nat.lt_of_lt_of_le ib (by change 3 + j ≤ 3 + (j + 2); omega)⟩⟩
  all_goals exact liveMore h 1

end Slots

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
