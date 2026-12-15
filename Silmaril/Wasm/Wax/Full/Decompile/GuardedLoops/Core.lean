module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Shape
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

/-! Read the numeric instruction tree, then check the entire Core module. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

namespace Slots

def idx (i : Nat) : Wasm.LocalIdx := ⟨⟨i % 2 ^ 32, Nat.mod_lt _ (by decide)⟩⟩

def corePair (p : Nat × Nat) : List Wasm.Instr := [.localGet (idx p.1), .localSet (idx p.2)]

end Slots

open Slots (Cursor idx corePair leave start edge advance)

def readArm (c : Cursor) (d : Nat) : List Target.BInstr → Option Plan
  | [.localGet 1, .brIf j, .localGet a, .localGet 1, .binOp (.i32 .sub), .localSet b, .br 1] =>
      if j = d ∧ a = c.active ∧ b = a then some .exit else none
  | .localGet i :: .localSet j :: ts => do
      let m ← Slots.classify c (i, j)
      return .op m (← readArm (advance c m) d ts)
  | .loop () none [.localGet a, .if () none inner []] :: ts => do
      if a ≠ c.active then none else
        let q ← readArm c (d + 2) inner
        return .child q (← readArm (leave c (finish c q)) d ts)
  | _ => none
termination_by ts => sizeOf ts

def Fits (p : Plan) : Prop := 2 + count p ≤ 2 ^ 32 ∧ 2 + 2 * depth p < 2 ^ 32

instance (p : Plan) : Decidable (Fits p) := inferInstanceAs (Decidable (_ ≤ _ ∧ _ < _))

def labelIdx (d : Nat) : Wasm.LabelIdx := ⟨⟨d % 2 ^ 32, Nat.mod_lt _ (by decide)⟩⟩

def tailCode (a d : Nat) : List Wasm.Instr :=
  [.localGet (idx 1), .brIf (labelIdx d), .localGet (idx a), .localGet (idx 1),
    .intBinOp .i32 .sub, .localSet (idx a), .br ⟨⟨1, by decide⟩⟩]

def frame (a : Nat) (ts : List Wasm.Instr) : Wasm.Instr :=
  .loop .empty [.localGet (idx a), .if_ .empty ts []]

def coreArm (c : Cursor) (d : Nat) : Plan → List Wasm.Instr
  | .exit => tailCode c.active d
  | .op a p => corePair (edge c a) ++ coreArm (advance c a) d p
  | .child q p => frame c.active (coreArm c (d + 2) q) :: coreArm (leave c (finish c q)) d p

def moduleCore (p : Plan) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[RoundTrip.i32, RoundTrip.i32], []⟩⟩]⟩]
    funcs := [⟨⟨⟨0, by decide⟩⟩, List.replicate (count p) RoundTrip.i32,
      [.block .empty [frame 0 (coreArm start 2 p)], .localGet (idx 0), .localSet (idx 1)]⟩] }

/-- Check the whole Core module, including fields outside the inferred body. -/
def inverse? (m : Wasm.Module) : Option Plan := do
  let t ← (Bridge.toTarget m).toOption
  let [⟨_, [.block () none [.loop () none [.localGet 0, .if () none ts []]],
    .localGet 0, .localSet 1]⟩] := t.code | none
  let p ← readArm start 2 ts
  if Fits p ∧ Bridge.moduleEq m (moduleCore p) then some p else none

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
