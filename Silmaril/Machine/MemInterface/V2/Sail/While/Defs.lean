module

public import Silmaril.Semantics.While.Syntax.Defs
public import Silmaril.Machine.MemInterface.V2.Free.Defs
public import Silmaril.Machine.MemInterface.V2.Restrict.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Control.Thms

/-!
# WHILE over Sail requests

An atom or guard is a free request tree. Bind sequences requests *within*
that tree. The residual syntax supplies iteration, sequencing and parallel
composition. At most one request runs per tick. Returned bytes and other
intermediate values can live in continuations. Returning `none` blocks that
subtree, whereas `skip` denotes successful completion.

The scheduler addresses persistent hardware threads by paths. A parallel
node suspends its parent, assigns its children distinct subpaths, and joins
when both are skip. Re-entering a path reuses the same thread and FIFO.
Fork and join do not flush any buffer. A client requiring synchronization
must issue explicit fences. No fairness or fresh-thread allocation is assumed.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.While

open Silmaril.Semantics.While.Syntax (PCmd)
open Free (FreeI)

variable {I J : Interface.{0, 0}} {A B G Q : Type}

abbrev Thread := List Bool

/-- Reuse the shared syntax for suspended computations. -/
abbrev Code (I : Interface.{0, 0}) :=
  PCmd (FreeI I (Option Unit)) (FreeI I (Option Bool))

def lower (atom : A → FreeI I (Option Unit)) (guard : G → FreeI I (Option Bool))
    (p : PCmd A G) : Code I :=
  p.map atom guard

def sequential (atom : A → FreeI I (Option Unit)) (guard : G → FreeI I (Option Bool))
    (p : Silmaril.Semantics.While.Syntax.Cmd A G) : Code I :=
  lower atom guard p.toPar

/-- Interpret a request tree via the existing restriction of the target free monad. -/
def adapt (f : Interface.Hom I J) (a : FreeI I A) : FreeI J A :=
  letI := MonadInterface.restrict (M := FreeI J) f
  FreeI.interp a

def translate (f : Interface.Hom I J) (p : Code I) : Code J :=
  p.map (adapt f) (adapt f)

/-- A single scheduling decision, with a continuation for the actual typed reply. -/
inductive Move (I : Interface.{0, 0}) (Q : Type) where
  | blocked
  | silent (next : Q)
  | request (c : I.Cmd) (k : I.Reply c → Q)

def Move.wrap (g : A → B) : Move I A → Move I B
  | .blocked => .blocked
  | .silent p => .silent (g p)
  | .request c k => .request c (g ∘ k)

def Move.map (f : Interface.Hom I J) (g : A → B) : Move I A → Move J B
  | .blocked => .blocked
  | .silent p => .silent (g p)
  | .request c k => .request (f.cmdMap c) (fun r => g (k (f.replyMap c r)))

/-- A stuck or partially evaluated term is not complete. -/
def done : Code I → Bool
  | .skip => true
  | _ => false

/-- Only the thread at the current path may take a non-parallel step. -/
def root (t : Thread) (m : Move I Q) : Move I Q :=
  if t.isEmpty then m else .blocked

/-- A loop unfolds once. Each subsequent test starts with the original guard. -/
def next : Code I → Thread → Move I (Code I)
  | .skip, _ => .blocked
  | .atom (.ret none), _ => .blocked
  | .atom (.ret (some _)), t => root t (.silent .skip)
  | .atom (.request c k), t => root t (.request c (fun r => .atom (k r)))
  | .ite (.ret none) _ _, _ => .blocked
  | .ite (.ret (some b)) p q, t => root t (.silent (if b then p else q))
  | .ite (.request c k) p q, t => root t (.request c (fun r => .ite (k r) p q))
  | .seq p q, t =>
      if done p then root t (.silent q) else (next p t).wrap (fun p' => .seq p' q)
  | .whileDo b p, t => root t (.silent (.ite b (.seq p (.whileDo b p)) .skip))
  | .par p q, [] => if done p && done q then .silent .skip else .blocked
  | .par p q, false :: ts => (next p ts).wrap (fun p' => .par p' q)
  | .par p q, true :: ts => (next q ts).wrap (fun q' => .par p q')

def program (I : Interface.{0, 0}) : Control.Program I Thread (Code I) where
  silent p t q := next p t = .silent q
  issue p t c r q := ∃ k, next p t = .request c k ∧ k r = q

end Silmaril.Machine.MemInterface.V2.Sail.While
