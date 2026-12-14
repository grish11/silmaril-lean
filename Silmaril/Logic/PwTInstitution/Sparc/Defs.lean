module

public import Silmaril.Logic.PwTInstitution.Deep.Thms
public import Silmaril.Semantics.PwT.Copy.Thms
public import Silmaril.Semantics.SparcTso.Evaluation.Thms
public import Silmaril.Semantics.SparcTso.Footprint.Defs

/-! # Shared memory assignments in SPARC While and PwT -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution.Sparc

open CategoryTheory Silmaril.Semantics
open PwT.Frontend (Cell Shared)

abbrev Program := SparcTso.Cmd PwT.Loc Int

def integer (b : UInt8) : Int := Int.ofNat b.toNat

/-- Erase PwT's scratch register. A SPARC variable is a memory read. -/
def program : Shared → Program
  | .skip => .skip
  | .put x b => .assign x.id (.val (integer b))
  | .copy x y _ => .assign x.id (.var y.id)
  | .seq a b => .seq (program a) (program b)
  | .par a b => .par (program a) (program b)

/-- Decode the common syntax. The caller supplies a scratch register per
copy by tree path (false for left, true for right). -/
def decode (scratch : List Bool → PwT.Reg) : Program → Option Shared
  | .skip => some .skip
  | .assign x (.val n) =>
    let b := UInt8.ofNat n.toNat
    if integer b = n then some (.put ⟨x⟩ b) else none
  | .assign x (.var y) => some (.copy ⟨x⟩ ⟨y⟩ (scratch []))
  | .seq a b => do
    return .seq (← decode (fun p => scratch (false :: p)) a)
      (← decode (fun p => scratch (true :: p)) b)
  | .par a b => do
    return .par (← decode (fun p => scratch (false :: p)) a)
      (← decode (fun p => scratch (true :: p)) b)
  | _ => none

def renameShared {S T : Signature} (f : S ⟶ T) : Shared → Shared
  | .skip => .skip
  | .put x b => .put ⟨resolve f.loc x.id⟩ b
  | .copy x y r => .copy ⟨resolve f.loc x.id⟩ ⟨resolve f.loc y.id⟩ (resolve f.reg r)
  | .seq a b => .seq (renameShared f a) (renameShared f b)
  | .par a b => .par (renameShared f a) (renameShared f b)

/-- The exact bracketing is initializer followed by (load then store). -/
def initialized (c : PwT.Copy) (i : UInt8) : Shared :=
  .seq (.put ⟨c.src⟩ i) (.copy ⟨c.dst⟩ ⟨c.src⟩ c.reg)

/-- Existential label observation on §3.2 program orders filtered by
Def. 2.3, from the given partial initial memory. -/
def tsoAllows (p : Program) (σ : PwT.Loc → Option Int)
    (obs : SparcTso.TPomset PwT.Loc Int → Prop) : Prop :=
  ∃ P ∈ p.ppo, (∃ T, SparcTso.TsoConsistent P T σ) ∧ obs P

def writes (x : PwT.Loc) (v : Int) (P : SparcTso.TPomset PwT.Loc Int) : Prop :=
  ∃ e, P.label e = .write x v

def copies (src dst : PwT.Loc) (u v : Int) (P : SparcTso.TPomset PwT.Loc Int) : Prop :=
  (∃ d, P.label d = .read src u) ∧ writes dst v P

/-- Candidate filters on physical PwT event names. -/
def storeModels (α : PwT.ThreadId) (x : PwT.Loc) (v : Nat) : Model concrete :=
  ⟨inclusion concrete, {P | ∃ e ∈ P.events, P.label e = ⟨.store .plain .relaxed x v, α⟩}⟩

def copyModels (c : PwT.Copy) (edge : Bool) : Model concrete :=
  ⟨inclusion concrete, {P | ∃ d e, c.Observes P d e ∧ (P.dep d e ↔ edge = true)}⟩

def query (α : PwT.ThreadId) (s : Shared) : Deep.Sentence concrete :=
  Deep.ofCommand α s.command true

/-- A global value and its empty buffer slot. -/
def slot (x : PwT.Loc) (v : Int) : SparcTso.BState PwT.Loc Int :=
  SparcTso.BState.union (SparcTso.BState.gl x v) (SparcTso.BState.bf x .zero)

/-- A finite execution state for the isolated two-location example. -/
def memory (c : PwT.Copy) (src dst : Int) : SparcTso.BState PwT.Loc Int :=
  SparcTso.BState.union (slot c.src src) (slot c.dst dst)

end Silmaril.Logic.PwTInstitution.Sparc
