module

import Silmaril.Semantics.While.Quotation.Defs

/-! # Quotation without a backend or semantic instances -/

namespace WhileQuotationTests

open Silmaril.Semantics.While

-- Neither definition supplies a target.
private def sequential := while%[x := 255; x := x + x]
private def parallel := pwhile%[if true then { skip ∥ skip } else { skip }]

example : sequential = (Syntax.Cmd.seq (.atom (.assign "x" (.val 255)))
    (.atom (.assign "x" (.bin (· + ·) (.var "x") (.var "x")))) :
    Program String UInt8 Empty) := rfl

example : parallel = (Syntax.PCmd.ite (.lit true) (.par .skip .skip) .skip :
    PProgram String UInt8 Empty) := rfl

-- The other side of an equality can determine the target after postponement.
example : while%[skip ∥ skip] = (Syntax.PCmd.par .skip .skip : Syntax.PCmd Nat Bool) := rfl

-- An expected parallel type works with the canonical entry point.
example : (while%[x := 1 + y * 3; while ¬ x < 2 ∧ true ∨ false do { skip };
    skip ∥ skip ∥ skip] : PProgram String UInt8 Empty) =
    .par (.seq (.atom (.assign "x" (.bin (· + ·) (.val 1)
      (.bin (· * ·) (.var "y") (.val 3)))))
      (.seq (.whileDo (.conn Bool.or (.conn Bool.and
        (.not (.rel (fun a b => decide (a < b)) (.var "x") (.val 2))) (.lit true))
        (.lit false)) .skip) .skip)) (.par .skip .skip) := rfl

-- Macro scopes on a generated identifier do not change its spelling.
local macro "readX%[" x:term "]" : term => `(while%[loc($x) := x])

example (x : String) : (readX%[x] : Program String UInt8 Empty) =
    .atom (.assign x (.var "x")) := rfl

-- Same spelling, different scopes. Only explicit hooks resolve Lean locals.
example (x decide : String) (v : UInt8) :
    (while%[if loc(x) = x then { decide := val(v) } else { loc(decide) := x }] :
      Program String UInt8 Empty) =
    .ite (.rel (fun a b => Decidable.decide (a = b)) (.var x) (.var "x"))
      (.atom (.assign "decide" (.val v))) (.atom (.assign decide (.var "x"))) := rfl

universe u v
variable {ι : Type u} {κ : Type v}

-- No equality or string conversion on identifiers, no operations on V.
example {V : Type v} (x : ι) (f : V → V → V) (r : V → V → Bool)
    (e : VExpr ι V) (b : BExpr ι V) (c : Program ι V Empty) :
    (while%[if conn(Bool.xor, ‹b›, rel(r, loc(x), ‹e›)) then
      { loc(x) := bin(f, loc(x), ‹e›) } else { ‹c› }] : Program ι V Empty) =
    .ite (.conn Bool.xor b (.rel r (.var x) e))
      (.atom (.assign x (.bin f (.var x) e))) c := rfl

-- Both reads, the target, the guard and the extension follow an arbitrary map.
private theorem map_quote (x y : ι) (f : ι → κ) :
    (while%[while loc(y) = 0 do { loc(x) := loc(y) + loc(y) ∥ atom(.extra x) }] :
      PProgram ι UInt8 ι).map (Atom.map f f) (BExpr.map f) =
    while%[while loc(f y) = 0 do {
      loc(f x) := loc(f y) + loc(f y) ∥ atom(.extra (f x)) }] := rfl

private structure Key where
  spelling : String

private instance : Quote.Names Key := ⟨Key.mk⟩

example (x : Key) : (while%[loc(x) := x] : Program Key UInt8 Empty) =
    .atom (.assign x (.var ⟨"x"⟩)) := rfl

-- A user-defined sequential carrier needs only the structural builder.
private inductive Tree where
  | done
  | leaf (a : Nat)
  | pair (p q : Tree)
  | branch (g : Bool) (p q : Tree)
  | loop (g : Bool) (p : Tree)

private instance : Quote.While Tree Nat Bool :=
  ⟨.done, .leaf, .pair, .branch, .loop⟩

example (g : Bool) (c : Tree) :
    (while%[atom(7); if ‹g› then { ‹c› } else { while ‹g› do { skip } }] : Tree) =
    .pair (.leaf 7) (.branch g c (.loop g .done)) := rfl

example {C A G : Type} [Quote.While C A G] (g : G) (a : A) :
    (while%[while ‹g› do { atom(a) }] : C) =
    Quote.While.whileDo g (Quote.While.atom a) := rfl

example {C A G : Type} [Quote.ParallelWhile C A G] (a : A) :
    (while%[atom(a) ∥ skip] : C) =
    Quote.ParallelWhile.par (Quote.While.atom a) Quote.While.skip := rfl

#check_failure while%[skip ∥ skip]
#check_failure (while%[unknown(7)] : Tree)
#check_failure (while%[x.y := 1] : Program String UInt8 Empty)
#check_failure (while%[skip ∥ skip] : Tree)
#check_failure (pwhile%[while true do { skip ∥ skip }] : Program String UInt8 Empty)
#check_failure (while%[x := 1] : Program ι UInt8 Empty)
#check_failure (while%[fence] : PProgram String UInt8 Empty)
#check_failure (while%[while x + 1 do { skip }] : Program String UInt8 Empty)
#check_failure (while%[x := true] : Program String UInt8 Empty)

end WhileQuotationTests
