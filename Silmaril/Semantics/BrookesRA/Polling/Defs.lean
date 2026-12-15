module

public import Silmaril.Semantics.BrookesRA.While.Thms
public import Silmaril.Semantics.BrookesRA.Publication.Thms

/-! A writer, a polling reader and a successful atomic update expressed
in the common deep WHILE language. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Polling

open Classical Publication
attribute [local instance] byte_countable

abbrev Cmd := Silmaril.Semantics.While.PProgram Unit UInt8 Unit

def waiting : Silmaril.Semantics.While.BExpr Unit UInt8 := .rel (· == ·) (.var ()) (.val 0)
def writer : Cmd := .atom (.assign () (.val 1))
def reader : Cmd := .seq (.whileDo waiting .skip) (.atom (.extra ()))
def test : Cmd := .par writer reader

/-- The extension leaf performs CAS and discards the returned old byte. -/
def extra (M : Model) (_ : Unit) : Behavior Unit UInt8 M Unit :=
  bind (cas () 1 2) fun _ => ret ()

def two : View Unit := fun _ => 2
def updated : Message Unit UInt8 := ⟨(), 2, 1, two⟩
def finalMem : Memory Unit UInt8 := insert updated (finish 1)

end Silmaril.Semantics.BrookesRA.Polling
