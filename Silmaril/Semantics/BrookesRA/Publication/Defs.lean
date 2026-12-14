module

public import Silmaril.Semantics.BrookesRA.Access.Thms

/-! A shared byte and a writer/reader with pre-evaluated constants.
The Fig. 4 literal expansion and its inclusion proof are in `Expanded`. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Publication

open Classical

theorem byte_countable : Countable UInt8 :=
  Function.Injective.countable (f := UInt8.toNat) fun _ _ h => UInt8.toNat_inj.mp h

attribute [local instance] byte_countable

def zero : View Unit := fun _ => 0
def one : View Unit := fun _ => 1
def init : Message Unit UInt8 := ⟨(), 0, -1, zero⟩
def release (v : UInt8) : Message Unit UInt8 := ⟨(), v, 0, one⟩
def start : Memory Unit UInt8 := {init}
def finish (v : UInt8) : Memory Unit UInt8 := insert (release v) start

def writer (M : Model) (v : UInt8) : Source.Term Unit UInt8 M Unit Unit :=
  Source.assign (Source.var id) (Source.var fun _ => v)

def reader (M : Model) : Source.Term Unit UInt8 M Unit UInt8 :=
  Source.modify (n := 0) (fun _ _ => none) (Source.var id)
    (Source.tuple (fun i => Fin.elim0 i))

def race (M : Model) (v : UInt8) : Source.Term Unit UInt8 M Unit (Unit × UInt8) :=
  Source.fork (writer M v) (reader M)

end Silmaril.Semantics.BrookesRA.Publication
