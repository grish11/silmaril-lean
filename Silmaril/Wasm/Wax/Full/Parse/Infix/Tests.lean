module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix.Tests

/-- `a-2-3*4` starts after a separator. -/
def input : Array LToken :=
  #[⟨.semi,⟨0,1⟩⟩,⟨.ident "a",⟨1,2⟩⟩,⟨.minus,⟨2,3⟩⟩,⟨.int "2",⟨3,4⟩⟩,
    ⟨.minus,⟨4,5⟩⟩,⟨.int "3",⟨5,6⟩⟩,⟨.star,⟨6,7⟩⟩,⟨.int "4",⟨7,8⟩⟩,⟨.eof,⟨8,8⟩⟩]

def expected : Instr Loc := .ofDesc (.binOp ⟨.sub,⟨4,5⟩⟩
    (.ofDesc (.binOp ⟨.sub,⟨2,3⟩⟩ (.ofDesc (.get ⟨"a",⟨1,2⟩⟩) ⟨1,2⟩)
      (.ofDesc (.int "2") ⟨3,4⟩)) ⟨1,4⟩)
    (.ofDesc (.binOp ⟨.mul,⟨6,7⟩⟩ (.ofDesc (.int "3") ⟨5,6⟩)
      (.ofDesc (.int "4") ⟨7,8⟩)) ⟨5,8⟩)) ⟨1,8⟩

theorem associated : (expr input (64*(input.size+1)) 0 false).run 1 = .ok ((expected,.plain),8) := by
  have a := Tree.name (ts := input) (i := 1) rfl
  have b := Tree.int (ts := input) (i := 3) rfl
  have c := Tree.int (ts := input) (i := 5) rfl
  have d := Tree.int (ts := input) (i := 7) rfl
  have ab := Tree.bin a rfl .sub b (by decide) (by decide) (by decide)
  have cd := Tree.bin c rfl .mul d (by decide) (by decide) (by decide)
  exact complete (Tree.bin ab rfl .sub cd (by decide) (by decide) (by decide)) rfl .eof

/-- `a < 1+2 == b`: the diagnostic belongs to `==`, not `+` or `b`. -/
def bad : Array LToken :=
  #[⟨.ident "a",⟨0,1⟩⟩,⟨.lt,⟨2,3⟩⟩,⟨.int "1",⟨4,5⟩⟩,⟨.plus,⟨5,6⟩⟩,
    ⟨.int "2",⟨6,7⟩⟩,⟨.equalequal,⟨8,10⟩⟩,⟨.ident "b",⟨11,12⟩⟩,⟨.eof,⟨12,12⟩⟩]

theorem mixed_chain : (expr bad (64*(bad.size+1)) 0 false).run 0 =
    .error ⟨⟨8,10⟩,"Comparison operators are not associative; add parentheses."⟩ := by
  have a := Tree.name (ts := bad) (i := 0) rfl
  have b := Tree.int (ts := bad) (i := 2) rfl
  have c := Tree.int (ts := bad) (i := 4) rfl
  have bc := Tree.bin b rfl .add c (by decide) (by decide) (by decide)
  exact chained a (by decide) rfl .lt bc (by decide) rfl .eq

end Silmaril.Wasm.Wax.Full.Parse.Infix.Tests
