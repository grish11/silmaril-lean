module

public import Silmaril.Semantics.PwT.Examples.Defs

/-!
# The Leaky Semicolon §4.5, a relaxed copy through a register

The denotations use the fixed-location Coq rules. Event 1 reads, event 2
writes, and an optional prefix writes at event 0. Only the dependency
from 1 to 2 varies. The syntax is independent of the two label values.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

structure Copy where
  thread : ThreadId
  reg : Reg
  src : Loc
  dst : Loc
  loaded : Value
  stored : Value

namespace Copy

def stmt (c : Copy) : Stmt :=
  .seq (.read c.reg c.src .relaxed) (.write c.dst .relaxed (.reg c.reg))

def prefixed (c : Copy) (i : Value) : Stmt :=
  .seq (.write c.src .relaxed (.val i)) c.stmt

def readLabel (c : Copy) : Action := ⟨.load false .relaxed c.src c.loaded, c.thread⟩

def writeLabel (c : Copy) : Action := ⟨.store .plain .relaxed c.dst c.stored, c.thread⟩

def guard (c : Copy) : Formula := .eqEE (.reg c.reg) (.val c.stored)

/-- One always enabled alternative. R3 still requires Q at the read. -/
noncomputable def load (c : Copy) : Model := by
  classical
  exact Model.ofNamed [1] (fun _ => c.readLabel) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) (fun e => if e = 1 then .q c.src else .tt)
    (fun D => readCase c.reg c.src 1 c.loaded (decide (D 1))) .tt

def store (c : Copy) : Model :=
  Model.ofNamed [2] (fun _ => c.writeLabel) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) (fun e => if e = 2 then c.guard else .tt)
    (fun _ => writePT c.dst (.reg c.reg) c.guard) c.guard

def edge (ordered : Bool) (d e : Event) : Prop := ordered = true ∧ d = 1 ∧ e = 2

theorem edge_irrefl (ordered : Bool) (e : Event) : ¬ edge ordered e e :=
  fun h => (by decide : (1 : Event) ≠ 2) (h.2.1.symm.trans h.2.2)

theorem edge_trans (ordered : Bool) {d e f : Event}
    (h : edge ordered d e) (k : edge ordered e f) : edge ordered d f :=
  ⟨h.1, h.2.1, k.2.2⟩

noncomputable def pair (c : Copy) (ordered : Bool) : Model :=
  buildSeq c.load c.store (edge ordered) (edge_irrefl ordered) (edge_trans ordered)

noncomputable def initialized (c : Copy) (i : Value) (ordered : Bool) : Model :=
  buildSeq (literalWrites [0] c.thread c.src i) (c.pair ordered)
    (edge ordered) (edge_irrefl ordered) (edge_trans ordered)

/-- Observe one read name and a destination write. Other writes, duplicate
list entries and additional dependencies are allowed. -/
structure Observes (c : Copy) (P : Model) (d e : Event) : Prop where
  readMem : d ∈ P.events
  writeMem : e ∈ P.events
  readLabel : P.label d = c.readLabel
  writeLabel : P.label e = c.writeLabel
  onlyRead : ∀ f ∈ P.events, (P.label f).isRead → f = d

end Copy
end Silmaril.Semantics.PwT
