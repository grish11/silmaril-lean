module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Defs

/-! # Compile ordered feedback to genuine iteration in Neel Krishnaswami's λ_iter -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open CategoryTheory
open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {a b : Row V}

abbrev NoOp (V : Type) : Dialect.{0,0} V PUnit := fun _ _ => Empty

/-- Reuse the acyclic compiler's structural operations. Its total
primitive step has empty domain here. -/
def layout (M : Model D) : Ordered.Model (NoOp V) :=
  ⟨M.value, M.State, M.Fault, fun op => nomatch op⟩

inductive Wiring (V : Type) where
  | wire (p : Prim (NoOp V))
  | enter (a : Row V)
  | turn (a : Row V)

def Wiring.src : Wiring V → SSA.Ty (AtomSort V)
  | .wire p => p.src
  | .enter a => packet a
  | .turn a => outcome (.control 2 :: a)

def Wiring.trg : Wiring V → SSA.Ty (AtomSort V)
  | .wire p => p.trg
  | .enter a => frame [a]
  | .turn a => .sum (outcome a) (packet a)

/-- A target effect symbol is exactly one source opcode, with its
ordered profiles. No instruction interprets a body or a loop. -/
structure Effect (D : Dialect.{0,0} V PUnit) where
  input : Row V
  output : Row V
  op : D input output

abbrev sig (D : Dialect.{0,0} V PUnit) : SSA.Sig :=
  ⟨AtomSort V, Wiring V, Effect D, Wiring.src, Wiring.trg, fun f => packet f.input, fun f => outcome f.output⟩

def action (M : Model D) :
    (p : Wiring V) → p.src.interp (carrier (layout M)) → p.trg.interp (carrier (layout M))
  | .wire p, x => Ordered.action (layout M) p x
  | .enter _, (xs, s) => ((xs, .unit), s)
  | .turn _, x => turn M x

def interpretation (M : Model D) : SSA.Interp (sig D) SSA.TypeModel.rel where
  base := carrier (layout M)
  pop p := ↾(action M p)
  eop f := fun x => M.step f.op x.1 x.2

abbrev Program (D : Dialect.{0,0} V PUnit) (g : Scope V) (b : Row V) (Γ : SSA.Ctx (sig D) := []) :=
  SSA.Tm (sig D) .imp (frame g :: Γ) (outcome b)

variable {Γ : SSA.Ctx (sig D)}

def continueWith (v : Program D g a Γ)
    (k : Program D (g ++ [a]) b (packet a :: frame g :: Γ)) : Program D g b Γ :=
  .case v (.inl (.var .z))
    (.let_ (.pop (S := sig D) (.wire (.resume g a)) (.pair (.var (.s .z)) (.var .z))) k)

/-- Package the result of one isolated activation as an exit or backedge. -/
def loopBody (t : Program D [a] (.control 2 :: a) (packet a :: Γ)) :
    SSA.Tm (sig D) .imp (packet a :: Γ) (.sum (outcome a) (packet a)) :=
  .pop (S := sig D) (.turn a) (.let_ (.pop (S := sig D) (.enter a) (.var .z)) t)

/-- The recursive variable carries only the current tuple and store.
The loop body has access to its own fresh local group. -/
def iterate (w : Operands g a)
    (t : Program D [a] (.control 2 :: a) (packet a :: frame g :: Γ)) : Program D g a Γ :=
  .iter (.pop (S := sig D) (.wire (.read w)) (.var .z)) (loopBody t)

/-- An executable compiler for all four constructors of grouped MLIR.
It requires neither a model nor a termination certificate. -/
def compile : {g : Scope V} → {b : Row V} → Code D g b →
    {Γ : SSA.Ctx (sig D)} → Program D g b Γ
  | _, _, .yield w, _ => .inr (.pop (S := sig D) (.wire (.read w)) (.var .z))
  | _, _, .prim f w k, _ =>
      continueWith (.eop (S := sig D) ⟨_, _, f⟩ (.pop (S := sig D) (.wire (.read w)) (.var .z))) (compile k)
  | _, _, .choose (params := a) w arms k, _ =>
      continueWith (SSA.Indexed.Iter.cases (fun _ => frame [a])
        (.pop (S := sig D) (.wire (.select w)) (.var .z)) (fun i => compile (arms i))) (compile k)
  | _, _, .feedback w body k, _ => continueWith (iterate w (compile body)) (compile k)

def lower (c : Code D g b) : Program D g b := compile c

end Silmaril.MLIRSSA.Ordered.Loops
