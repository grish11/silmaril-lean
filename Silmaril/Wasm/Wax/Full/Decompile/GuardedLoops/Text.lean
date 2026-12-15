module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

namespace Slots

open Target

def suffix (i : Nat) : String := s!"n_{i}"
def name : Nat → String
  | 0 => "n"
  | 1 => "k"
  | i + 2 => suffix (i + 2)

def ref (i : Nat) : TIdx := .id (name i)

def decls (r : Nat) : List (Option String × TValType) :=
  (List.range r).map fun i => (some (name (2 + i)), .i32)

def localNames (r : Nat) : List (Nat × String) :=
  (List.range (2 + r)).map fun i => (i, name i)

end Slots

def stepCode {R : Target.Spelling} (n k : R.Idx) : List (Target.Instr R) :=
  [.localGet n, .localGet k, .binOp (.i32 .sub), .localSet n]

open Target
open Slots (Cursor ref advance edge leave pair decls)

def tailText (a : Nat) (x : String) : List TInstr :=
  stepCode (R := .text) (ref a) (.id "k") ++ [.br (.id x)]

def around (a : Nat) (x : String) (ts : List TInstr) : TInstr :=
  .loop (some x) none [.localGet (ref a), .if none none ts []]

/-- Source exits refer to e. The back edge refers to the current loop. -/
inductive TextArm : Cursor → String → Plan → List TInstr → Prop where
  | exit (c x) : TextArm c x .exit ([.localGet (.id "k"), .brIf (.id "e")] ++ tailText c.active x)
  | op {c x p ts} (a) : TextArm (advance c a) x p ts →
      TextArm c x (.op a p) (pair (R := .text) ref (edge c a) ++ ts)
  | child {c x y q p is ts} : y ≠ "e" → TextArm c y q is →
      TextArm (leave c (finish c q)) x p ts → TextArm c x (.child q p) (around c.active y is :: ts)

def textCode (x : String) (ts : List TInstr) : List TInstr :=
  [.block (some "e") none [around 0 x ts], .localGet (.id "n"), .localSet (.id "k")]

def textModule (p : Plan) (x : String) (ts : List TInstr) : Target.Text.Module :=
  { fields := [.func (some "f") (none, some ⟨#[(some "n", .i32), (some "k", .i32)], #[]⟩)
      (decls (count p)) (textCode x ts) [] none] }

/-- Keep production names in the output. Only the payload is projected to Core. -/
def output (p : Plan) (x : String) (ts : List Target.TInstr) : Target.Output :=
  { payload := target p
    metadata := { names := { functions := [(0, "f")], locals := [(0, Slots.localNames (count p))],
                             labels := [(0, Resolve.labelNames (textCode x ts))] } } }

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
