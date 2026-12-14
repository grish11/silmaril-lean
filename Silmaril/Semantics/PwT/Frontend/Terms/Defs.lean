module

public import Silmaril.Semantics.PwT.Defs

/-! Pure expressions over the three atoms of PwT Language.v. Equality selection
is a frontend extension, interpreted symbolically in the existing formula language. -/

@[expose] public section

namespace Silmaril.Semantics.PwT.Frontend

/-- Coq numbers registers and locations with positives. Tag shared memory
at the frontend boundary so a store target cannot be used as a register. -/
structure Cell where
  id : Loc
  deriving DecidableEq, Repr

/-- Independent maps on the three name spaces. Q follows the location map. -/
structure Names where
  reg : Reg → Reg := id
  loc : Loc → Loc := id
  event : Event → Event := id

namespace Names

def comp (g f : Names) : Names := ⟨g.reg ∘ f.reg, g.loc ∘ f.loc, g.event ∘ f.event⟩

def pull (f : Names) (w : World) : World :=
  ⟨w.loc ∘ f.loc, w.reg ∘ f.reg, w.ereg ∘ f.event, w.q ∘ f.loc⟩

def atom (f : Names) : Expr → Expr
  | .val v => .val v
  | .reg r => .reg (f.reg r)
  | .ereg e => .ereg (f.event e)

def formula (f : Names) : Formula → Formula
  | .eqEE a b => .eqEE (f.atom a) (f.atom b)
  | .eqLE x a => .eqLE (f.loc x) (f.atom a)
  | .q x => .q (f.loc x)
  | .neg p => .neg (f.formula p)
  | .disj p q => .disj (f.formula p) (f.formula q)
  | .ff => .ff

end Names

/-- Single source value sort (Nat). No constructor reads shared memory. -/
inductive Term where
  | atom (a : Expr)
  | ifEq (a b yes no : Term)
  deriving DecidableEq, Repr

namespace Term

def lit (v : Value) := atom (.val v)
def byte (v : UInt8) := lit v.toNat
def var (r : Reg) := atom (.reg r)
def event (e : Event) := atom (.ereg e)

def eq (a b : Term) := ifEq a b (lit 1) (lit 0)
def select (test yes no : Term) := ifEq test (lit 0) no yes
def not (a : Term) := eq a (lit 0)
def and (a b : Term) := select a (select b (lit 1) (lit 0)) (lit 0)
def or (a b : Term) := select a (lit 1) (select b (lit 1) (lit 0))

/-- Expand the first n cases of byte addition. The arithmetic is UInt8
addition. Outside the enumerated cases the caller supplies the result. -/
def byteCases (t : Term) (k : UInt8) (outside : Term) : Nat → Term
  | 0 => outside
  | n + 1 => ifEq t (lit n) (byte (UInt8.ofNat n + k)) (byteCases t k outside n)

/-- Modular byte addition by a constant, with an explicit non-byte branch. -/
def byteAdd (t : Term) (k : UInt8) (outside : Term) := byteCases t k outside 256

def eval (w : World) : Term → Value
  | .atom a => a.eval w
  | .ifEq a b c d => if a.eval w = b.eval w then c.eval w else d.eval w

/-- Syntactic occurrences, including both branches, in source order. -/
def atoms : Term → List Expr
  | .atom a => [a]
  | .ifEq a b c d => a.atoms ++ b.atoms ++ c.atoms ++ d.atoms

def regs (t : Term) := t.atoms.flatMap Expr.usedRegs
def events (t : Term) := t.atoms.flatMap Expr.usedERegs

/-- Simultaneous substitution. Inserted terms are not traversed again. -/
def bind (σ : Expr → Term) : Term → Term
  | .atom a => σ a
  | .ifEq a b c d => .ifEq (a.bind σ) (b.bind σ) (c.bind σ) (d.bind σ)

def rename (f : Names) := bind (atom ∘ f.atom)
def substReg (t : Term) (r : Reg) (m : Term) := t.bind (fun a => if a = .reg r then m else atom a)
def substEvent (t : Term) (e : Event) (m : Term) := t.bind (fun a => if a = .ereg e then m else atom a)

/-- Lift an atom test through a value tree. All branches use the incoming world.
In particular this introduces neither temporary registers nor memory events. -/
def lower : Term → (Expr → Formula) → Formula
  | .atom a, k => k a
  | .ifEq a b c d, k =>
    let g := a.lower fun x => b.lower fun y => .eqEE x y
    (g.conj (c.lower k)).disj (g.neg.conj (d.lower k))

def test (t : Term) : Formula := t.lower fun a => .neg (.eqEE a (.val 0))
def matchesValue (t : Term) (v : Value) : Formula := t.lower fun a => .eqEE a (.val v)
def assignPT (r : Reg) (t : Term) : Transformer := fun p => t.lower fun a => p.substReg r a
def storePT (x : Cell) (t : Term) (enabled : Formula) : Transformer :=
  fun p => t.lower fun a => writePT x.id a enabled p

end Term
end Silmaril.Semantics.PwT.Frontend
