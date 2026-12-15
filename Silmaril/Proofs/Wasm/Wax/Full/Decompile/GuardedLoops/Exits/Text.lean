module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Target
open GuardedLoops.Slots (Cursor ref advance edge leave pair decls)

def scopedLoop (a : Nat) (name back : String) (ts : List TInstr) : TInstr :=
  .block (some name) none [around a back ts]

inductive Printed : List String → Cursor → String → Tree → List TInstr → Prop where
  | step {ns} (c x) : Printed ns c x .step (tailText c.active x)
  | exit {ns name i} (c x) : Visible name ns i →
      Printed ns c x (.exit i) ([.localGet (.id "k"), .brIf (.id name)] ++ tailText c.active x)
  | before {ns c x name i p ts} : Visible name ns i → Printed ns c x p ts →
      Printed ns c x (.before i p) (.localGet (.id "k") :: .brIf (.id name) :: ts)
  | op {ns c x p ts} (a) : Printed ns (advance c a) x p ts →
      Printed ns c x (.op a p) (pair (R := .text) ref (edge c a) ++ ts)
  | nest {ns c x y name q p is ts} : y ∉ name :: ns → Printed (name :: ns) c y q is →
      Printed ns (leave c (finish c q.layout)) x p ts →
      Printed ns c x (.nest q p) (scopedLoop c.active name y is :: ts)
  | bare {ns c x y q p is ts} : y ∉ ns → Printed ns c y q is →
      Printed ns (leave c (finish c q.layout)) x p ts →
      Printed ns c x (.bare q p) (around c.active y is :: ts)

def printedCode (name back : String) (ts : List TInstr) (w : Root) : List TInstr :=
  [match w with | .wrapped => scopedLoop 0 name back ts | .bare => around 0 back ts, .localGet (.id "n"), .localSet (.id "k")]

def printedModule (p : Tree) (name back : String) (ts : List TInstr) (w : Root) : Target.Text.Module :=
  { fields := [.func (some "f") (none, some ⟨#[(some "n", .i32), (some "k", .i32)], #[]⟩)
      (decls (count p.layout)) (printedCode name back ts w) [] none] }

def resolved (p : Tree) (name back : String) (ts : List TInstr) (w : Root) : Target.Output :=
  { payload := payload p w
    metadata := { names := { functions := [(0, "f")], locals := [(0, GuardedLoops.Slots.localNames (count p.layout))],
                             labels := [(0, Resolve.labelNames (printedCode name back ts w))] } } }

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
