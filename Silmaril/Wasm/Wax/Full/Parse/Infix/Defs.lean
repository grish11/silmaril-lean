module

public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix

/-- Grammar terminals, from comparisons to multiplication. Independent of `binOpOf?`. -/
inductive Op : Token → Nat → BinOp → Prop where
  | eq : Op .equalequal 4 .eq
  | ne : Op .bangequal 4 .ne
  | lt : Op .lt 4 (.lt none)
  | lts : Op .lts 4 (.lt (some .signed))
  | ltu : Op .ltu 4 (.lt (some .unsigned))
  | gt : Op .gt 4 (.gt none)
  | gts : Op .gts 4 (.gt (some .signed))
  | gtu : Op .gtu 4 (.gt (some .unsigned))
  | le : Op .le 4 (.le none)
  | les : Op .les 4 (.le (some .signed))
  | leu : Op .leu 4 (.le (some .unsigned))
  | ge : Op .ge 4 (.ge none)
  | ges : Op .ges 4 (.ge (some .signed))
  | geu : Op .geu 4 (.ge (some .unsigned))
  | or : Op .pipe 5 .or
  | xor : Op .caret 6 .xor
  | and : Op .ampersand 7 .and
  | shl : Op .shl 8 .shl
  | shrs : Op .shrs 8 (.shr .signed)
  | shru : Op .shru 8 (.shr .unsigned)
  | add : Op .plus 9 .add
  | sub : Op .minus 9 .sub
  | mul : Op .star 10 .mul
  | div : Op .slash 10 (.div none)
  | divs : Op .slashs 10 (.div (some .signed))
  | divu : Op .slashu 10 (.div (some .unsigned))
  | rems : Op .percents 10 (.rem .signed)
  | remu : Op .percentu 10 (.rem .unsigned)

/-- Located, unparenthesized infix trees over integer and identifier tokens.
Indices: half-open token interval, root tier, whole byte span, exact AST.
Both children bind tighter, except that a non-comparison may have a left
child of the same tier. No parser state, fuel, or execution premise. -/
inductive Tree (ts : Array LToken) : Nat → Nat → Nat → Loc → Instr Loc → Prop where
  | int {i s l} : ts[i]? = some ⟨.int s,l⟩ → Tree ts i (i+1) 11 l (.ofDesc (.int s) l)
  | name {i s l} : ts[i]? = some ⟨.ident s,l⟩ →
      Tree ts i (i+1) 11 l (.ofDesc (.get ⟨s,l⟩) l)
  | bin {i k j a b q l r x y t o m} : Tree ts i k a l x →
      ts[k]? = some ⟨t,m⟩ → Op t q o → Tree ts (k+1) j b r y →
      q ≤ a → (q = 4 → q < a) → q < b →
      Tree ts i j q ⟨l.start,r.stop⟩ (.ofDesc (.binOp ⟨o,m⟩ x y) ⟨l.start,r.stop⟩)

/-- Flat candidate syntax: an atom followed by any number of operator/atom pairs.
Unlike `Tree`, this makes no associativity or precedence choices and admits chains. -/
inductive Atom (ts : Array LToken) (i : Nat) : Prop where
  | int {s l} : ts[i]? = some ⟨.int s,l⟩ → Atom ts i
  | name {s l} : ts[i]? = some ⟨.ident s,l⟩ → Atom ts i

inductive Flat (ts : Array LToken) (i : Nat) : Nat → Prop where
  | first : Atom ts i → Flat ts i (i+1)
  | more {k t m q o} : Flat ts i k → ts[k]? = some ⟨t,m⟩ → Op t q o →
      Atom ts (k+1) → Flat ts i (k+2)

/-- An explicit non-consuming expression boundary. -/
inductive End : Token → Prop where
  | semi : End .semi
  | eof : End .eof
  | rparen : End .rparen
  | rbrace : End .rbrace
  | rbracket : End .rbracket
  | comma : End .comma

end Silmaril.Wasm.Wax.Full.Parse.Infix
