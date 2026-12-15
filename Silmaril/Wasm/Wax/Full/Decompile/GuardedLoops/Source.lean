module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Shape
public import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops

inductive Move where
  | n
  | k

namespace Source

open Fragment.ParseProfile

def dest : Move → String | .n => "n" | .k => "k"
def rhs : Move → String | .n => "k" | .k => "n"

def head : List PTok :=
  [.word "fn", .ident "f", .word "(", .ident "n", .word ":", .ident "i32", .word ",",
   .ident "k", .word ":", .ident "i32", .word ")", .word "{", .word "'", .ident "e",
   .word ":", .word "do", .word "{", .word "while", .ident "n", .word ":", .word "(",
   .ident "n", .word "-=", .ident "k", .word ")", .word "{"]

def piece (a : Move) : List PTok := [.ident (dest a), .word "=", .ident (rhs a), .word ";"]

def branchWords : List PTok :=
  [.word "br_if", .word "'", .ident "e", .ident "k", .word ";"]

def kinds (a : Move) : List Token := [.ident (dest a), .equal, .ident (rhs a), .semi]

def beginKinds : List Token :=
  [.fn, .ident "f", .lparen, .ident "n", .colon, .ident "i32", .comma, .ident "k", .colon,
   .ident "i32", .rparen, .lbrace, .quote, .ident "e", .colon, .do_, .lbrace,
   .while_, .ident "n", .colon, .lparen, .ident "n", .minusequal, .ident "k", .rparen, .lbrace]

def branchKinds : List Token := [.brIf, .quote, .ident "e", .ident "k", .semi]

structure Site where
  left : Loc
  right : Loc
  whole : Loc

abbrev Marked := Move × Site

def readLocal (name : String) (l : Loc) : Instr Loc := Parse.mkI (.get ⟨name, l⟩) l

def assignment (m : Marked) : Instr Loc :=
  Parse.mkI (.set ⟨dest m.1, m.2.left⟩ none (readLocal (rhs m.1) m.2.right)) m.2.whole

def update (l : Site) (o : Loc) : Instr Loc :=
  Parse.mkI (.set ⟨"n", l.left⟩ (some ⟨.sub, o⟩) (readLocal "k" l.right)) l.whole

def branch (l : Site) : Instr Loc := Parse.mkI (.brIf ⟨"e", l.left⟩ (readLocal "k" l.right)) l.whole

structure LoopSites where
  guard : Loc
  step : Site
  operator : Loc
  body : Loc
  loop : Loc

structure Sites where
  field : Loc
  name : Loc
  n : Loc
  nParam : Loc
  k : Loc
  kParam : Loc
  label : Loc
  blockBody : Loc
  block : Loc
  inner : LoopSites

def funcSign (a b c d : Loc) : FuncType :=
  ⟨[⟨(some ⟨"n", a⟩, .i32), b⟩, ⟨(some ⟨"k", c⟩, .i32), d⟩], []⟩

def introWords : List PTok :=
  [.word "let", .ident "n", .word ":", .ident "i32", .word "=", .ident "n", .word ";"]

def closeWords : List PTok := [.word "}", .word "}"] ++ piece .k ++ [.word "}"]

def introKinds : List Token := [.let_, .ident "n", .colon, .ident "i32", .equal, .ident "n", .semi]
def closeKinds : List Token := [.rbrace, .rbrace] ++ kinds .k ++ [.rbrace, .eof]

def binding (b : Site) : Instr Loc :=
  Parse.mkI (.let_ [(some ⟨"n", b.left⟩, some .i32)] (some (readLocal "n" b.right))) b.whole

end Source

namespace Slots

open Source Fragment.ParseProfile

abbrev LocatedOp := Op × Site

def words : Op → List PTok
  | .bind => Source.introWords
  | .n => piece .n
  | .k => piece .k

def kinds : Op → List Token
  | .bind => Source.introKinds
  | .n => Source.kinds .n
  | .k => Source.kinds .k

def stmt : LocatedOp → Instr Loc
  | (.bind, b) => Source.binding b
  | (.n, b) => assignment (.n, b)
  | (.k, b) => assignment (.k, b)

end Slots

open Source Fragment.ParseProfile

-- Skip the module and labelled block prefix for recursive while statements.
def header := beginKinds.drop 17
def intro := head.drop 17

def items : Plan → List Token
  | .exit => Source.branchKinds
  | .op a p => Slots.kinds a ++ items p
  | .child q p => header ++ items q ++ .rbrace :: items p

def words : Plan → List PTok
  | .exit => Source.branchWords
  | .op a p => Slots.words a ++ words p
  | .child q p => intro ++ words q ++ .word "}" :: words p

def tokens (p : Plan) := beginKinds ++ items p ++ Source.closeKinds
def spelling (p : Plan) := spell (head ++ words p ++ Source.closeWords)

def loop (bs : List (Instr Loc)) (l : LoopSites) : Instr Loc :=
  Parse.mkI (.while_ none (readLocal "n" l.guard) (some (update l.step l.operator))
    ⟨bs, l.body⟩) l.loop

/-- Located source grammar, independent of parsing and compilation. -/
inductive Body : Plan → List (Instr Loc) → Prop where
  | exit (z) : Body .exit [branch z]
  | op (a z) {p bs} : Body p bs → Body (.op a p) (Slots.stmt (a, z) :: bs)
  | child (l) {q p is bs} : Body q is → Body p bs → Body (.child q p) (loop is l :: bs)

def block (bs : List (Instr Loc)) (x y z : Loc) (l : LoopSites) : Instr Loc :=
  Parse.mkI (.block (some ⟨"e", x⟩) ⟨[], []⟩ ⟨[loop bs l], y⟩) z

def moduleAST (bs : List (Instr Loc)) (post : Site) (l : Sites) : Module Loc :=
  [⟨.func ⟨"f", l.name⟩ none (some (funcSign l.n l.nParam l.k l.kParam))
    (none, [block bs l.label l.blockBody l.block l.inner, assignment (.k, post)]) [], l.field⟩]

def Admitted (p : Plan) (m : Module Loc) : Prop :=
  ∃ bs post l, Body p bs ∧ m = moduleAST bs post l

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops
