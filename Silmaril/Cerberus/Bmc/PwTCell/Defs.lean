module

public import Silmaril.Machine.PwTTrace.Defs
public import Silmaril.Semantics.PwT.Examples.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

/-! # One relaxed store followed by one relaxed load of the same scalar -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PwTCell

open Semantics.PwT

abbrev Byte := Fin 256

def thread : ThreadId := ⟨2, by decide⟩
def cell : Loc := ⟨1, by decide⟩
def dest : Reg := ⟨1, by decide⟩

def program (v : Byte) : Stmt :=
  .seq (.write cell .relaxed (.val v.val)) (.read dest cell .relaxed)

def store (v : Byte) : Action := ⟨.store .plain .relaxed cell v.val, thread⟩
def load (r : Byte) : Action := ⟨.load false .relaxed cell r.val, thread⟩

def word (v r : Byte) : List Action := [store v, load r]

/-- R4 has one unconditional guard. The load precondition is Q(cell). -/
noncomputable def reader (r : Byte) : Model := by
  classical
  exact Model.ofNamed [1] (fun _ => load r) Nat.lt Nat.lt_irrefl Nat.lt_trans
    (fun e => if e = 1 then .q cell else .tt)
    (fun D => readPT [1] dest cell (fun _ => r.val) (fun _ => .tt) D dest) .tt

/-- Choose distinct names and the forward edge. -/
noncomputable def result (v r : Byte) : Model :=
  buildSeq (literalWrites [0] thread cell v.val) (reader r) Nat.lt Nat.lt_irrefl Nat.lt_trans

/-- Atomic single-cell policy. Only ordinary relaxed accesses to this cell
by this thread are in the alphabet. -/
def memory : Cslib.LTS Byte Action where
  Tr s a t := a = store t ∨ (a = load s ∧ t = s)

/-- Vertex 0 is the extra initial write (ID 2). Ordinary vertices 1 and 2
retain the PwT names 0 and 1. Only the ordinary pair contributes raw po. -/
def pre : Preexec.Preexecution Unit :=
  ⟨[⟨2, .pos, fun _ => true, "initial"⟩],
    [⟨0, .pos, fun _ => true, "store"⟩, ⟨1, .pos, fun _ => true, "load"⟩],
    [(0, 1)], [], [], [], []⟩

def valueAt (i v r : Byte) (a : Fin 3) : Byte :=
  if a = 0 then i else if a = 1 then v else r

/-- Scalar equality is the entire indexed value test. Only vertex 2 reads,
so the parameter enumerates every relevant RF choice. -/
def candidate (i v r : Byte) (source : Fin 3) : ConcreteRC11.Candidate 3 where
  event a := if a = 0 then ⟨.initial, .store .na⟩
    else if a = 1 then ⟨.ordinary thread.val, .store .relaxed⟩
    else ⟨.ordinary thread.val, .load .relaxed⟩
  sameLoc _ _ := true
  rfInv _ := source
  coClock a := Int.ofNat a.val
  value :=
    { wholeWriteUnspecified := fun _ => false
      indexedWriteUnspecified := fun _ _ => false
      readSpecified := fun _ => true
      integerRange := fun _ => some true
      readEqIndexed := fun a b => valueAt i v r a == valueAt i v r b }

/-- Read back active, visible vertices in carrier order. In this fragment
that order agrees with po. CAT forms alone contain no scalar payload. -/
def readout (i v r : Byte) (source : Fin 3) : Option (List (Event × Action)) :=
  let c := candidate i v r source
  let η := c.envForRC11 pre () false
  let visible := (Cat.vertices 3).filter fun a => η.active a && η.visible a
  visible.mapM fun a => do
    let event := c.event a
    guard (event.thread == .ordinary thread.val)
    let b := valueAt i v r a
    let act ← match event.form with
      | .store .relaxed => some (store b)
      | .load .relaxed => some (load b)
      | _ => none
    return (PreexecCat.actionId pre a, act)

/-- Keep evaluator failure distinct from every classification. -/
def verdict (i v r : Byte) (source : Fin 3) : Option ConcreteRC11.Classification :=
  (ConcreteRC11.run pre () (candidate i v r source) false).toOption.map
    ConcreteRC11.Result.classification

end Silmaril.Cerberus.Bmc.PwTCell
