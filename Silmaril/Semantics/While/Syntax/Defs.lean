module

public import Init

/-! # WHILE syntax

The alphabets supply command leaves and guards. A leaf may package a typed
assignment or another operation. Its interpretation determines whether it
executes atomically. Both grammars are finite trees, even when a loop denotes
an infinite execution.
-/

@[expose] public section

namespace Silmaril.Semantics.While.Syntax

universe u v u' v' w

/-- Sequential WHILE with command alphabet `A` and guard alphabet `G`. -/
inductive Cmd (A : Type u) (G : Type v) : Type (max u v) where
  | skip
  | atom (op : A)
  | seq (left right : Cmd A G)
  | ite (guard : G) (yes no : Cmd A G)
  | whileDo (guard : G) (body : Cmd A G)
  deriving DecidableEq, Repr

/-- Parallel WHILE allows parallel composition in any subtree. -/
inductive PCmd (A : Type u) (G : Type v) : Type (max u v) where
  | skip
  | atom (op : A)
  | seq (left right : PCmd A G)
  | ite (guard : G) (yes no : PCmd A G)
  | whileDo (guard : G) (body : PCmd A G)
  | par (left right : PCmd A G)
  deriving DecidableEq, Repr

variable {A : Type u} {G : Type v} {A' : Type u'} {G' : Type v'} {R : Type w}

namespace Cmd

/-- Translate leaves and guards, preserving the shape of the tree. -/
def map (f : A → A') (g : G → G') : Cmd A G → Cmd A' G'
  | .skip => .skip
  | .atom a => .atom (f a)
  | .seq c d => .seq (map f g c) (map f g d)
  | .ite b c d => .ite (g b) (map f g c) (map f g d)
  | .whileDo b c => .whileDo (g b) (map f g c)

/-- Include a sequential tree with its original order and bracketing. -/
def toPar : Cmd A G → PCmd A G
  | .skip => .skip
  | .atom a => .atom a
  | .seq c d => .seq (toPar c) (toPar d)
  | .ite b c d => .ite b (toPar c) (toPar d)
  | .whileDo b c => .whileDo b (toPar c)

/-- Replace each constructor by its handler. The loop handler receives the
guard and the folded body once and determines the meaning of iteration. -/
def fold (s : R) (a : A → R) (q : R → R → R) (i : G → R → R → R)
    (l : G → R → R) : Cmd A G → R
  | .skip => s
  | .atom x => a x
  | .seq c d => q (fold s a q i l c) (fold s a q i l d)
  | .ite b c d => i b (fold s a q i l c) (fold s a q i l d)
  | .whileDo b c => l b (fold s a q i l c)

end Cmd

namespace PCmd

/-- Translate leaves and guards, preserving all parallel nodes. -/
def map (f : A → A') (g : G → G') : PCmd A G → PCmd A' G'
  | .skip => .skip
  | .atom a => .atom (f a)
  | .seq c d => .seq (map f g c) (map f g d)
  | .ite b c d => .ite (g b) (map f g c) (map f g d)
  | .whileDo b c => .whileDo (g b) (map f g c)
  | .par c d => .par (map f g c) (map f g d)

/-- The handlers of `Cmd.fold` followed by a parallel composition handler. -/
def fold (s : R) (a : A → R) (q : R → R → R) (i : G → R → R → R)
    (l : G → R → R) (p : R → R → R) : PCmd A G → R
  | .skip => s
  | .atom x => a x
  | .seq c d => q (fold s a q i l p c) (fold s a q i l p d)
  | .ite b c d => i b (fold s a q i l p c) (fold s a q i l p d)
  | .whileDo b c => l b (fold s a q i l p c)
  | .par c d => p (fold s a q i l p c) (fold s a q i l p d)

end PCmd
end Silmaril.Semantics.While.Syntax
