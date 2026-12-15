module

public import Silmaril.Semantics.While.Expressions.Defs
public meta import Lean.Elab.Term
public meta import Lean.Elab.Macro

/-! # Syntax builders and scoped WHILE quotation

The expected command type selects the atom and guard alphabets. No builder
interprets a command or imposes equations on its target.
-/

@[expose] public section

namespace Silmaril.Semantics.While.Quote

universe u v w

/-- Structural operations for sequential syntax over opaque leaves. -/
class While (C : Type u) (A : outParam (Type v)) (G : outParam (Type w)) where
  skip : C
  atom : A → C
  seq : C → C → C
  ite : G → C → C → C
  whileDo : G → C → C

/-- Required only when the quotation contains a parallel node. -/
class ParallelWhile (C : Type u) (A : outParam (Type v)) (G : outParam (Type w))
    extends While C A G where
  par : C → C → C

/-- An assignment is one possible command leaf. -/
class Assignment (A : Type u) (ι : outParam (Type v)) (E : outParam (Type w)) where
  assign : ι → E → A

/-- The function-valued binary expression signature. -/
class Value (E : Type u) (ι : outParam (Type v)) (V : outParam (Type w)) where
  val : V → E
  var : ι → E
  bin : (V → V → V) → E → E → E

/-- The corresponding Boolean expression signature. -/
class Guard (G : Type u) (E : outParam (Type v)) (V : outParam (Type w)) where
  lit : Bool → G
  not : G → G
  rel : (V → V → Bool) → E → E → G
  conn : (Bool → Bool → Bool) → G → G → G

/-- Optional interpretation of bare spellings. Typed `loc(t)` bypasses it. -/
class Names (ι : Type u) where
  name : String → ι

instance : Names String := ⟨id⟩

/-- Optional syntax for a fence. Its meaning belongs to the target. -/
class Fence (C : Type u) where
  fence : C

variable {A : Type u} {G : Type v} {ι : Type u} {V : Type v} {X : Type w}

instance : While (Syntax.Cmd A G) A G :=
  ⟨.skip, .atom, .seq, .ite, .whileDo⟩

instance : ParallelWhile (Syntax.PCmd A G) A G :=
  { toWhile := ⟨.skip, .atom, .seq, .ite, .whileDo⟩, par := .par }

instance : Assignment (Atom ι V X) ι (VExpr ι V) := ⟨.assign⟩
instance : Value (VExpr ι V) ι V := ⟨.val, .var, .bin⟩
instance : Guard (BExpr ι V) (VExpr ι V) V := ⟨.lit, .not, .rel, .conn⟩

end Silmaril.Semantics.While.Quote

end

public meta section

open Lean

-- Keep the registered category and parser names for existing SPARC clients.
namespace Silmaril.Semantics.SparcTso

declare_syntax_cat sparcExpr (behavior := symbol)
syntax:max ident : sparcExpr
syntax:max num : sparcExpr
syntax:max "-" num : sparcExpr
syntax:max &"true" : sparcExpr
syntax:max &"false" : sparcExpr
syntax:max &"val" "(" term ")" : sparcExpr
syntax:max &"loc" "(" term ")" : sparcExpr
syntax:max "‹" term "›" : sparcExpr
syntax:max "(" sparcExpr ")" : sparcExpr
syntax:70 sparcExpr:70 " * " sparcExpr:71 : sparcExpr
syntax:65 sparcExpr:65 " + " sparcExpr:66 : sparcExpr
syntax:50 sparcExpr:51 " = " sparcExpr:51 : sparcExpr
syntax:50 sparcExpr:51 " < " sparcExpr:51 : sparcExpr
syntax:40 "¬ " sparcExpr:40 : sparcExpr
syntax:35 sparcExpr:36 " ∧ " sparcExpr:35 : sparcExpr
syntax:30 sparcExpr:31 " ∨ " sparcExpr:30 : sparcExpr
syntax:max &"bin" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr
syntax:max &"rel" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr
syntax:max &"conn" "(" term ", " sparcExpr ", " sparcExpr ")" : sparcExpr

declare_syntax_cat sparcCmd (behavior := symbol)
syntax:max &"skip" : sparcCmd
syntax:max &"fence" : sparcCmd
syntax:max ident " := " sparcExpr : sparcCmd
syntax:max &"loc" "(" term ")" " := " sparcExpr : sparcCmd
syntax:max "‹" term "›" : sparcCmd
syntax:max "(" sparcCmd ")" : sparcCmd
syntax:20 sparcCmd:21 "; " sparcCmd:20 : sparcCmd
syntax:10 sparcCmd:11 " ∥ " sparcCmd:10 : sparcCmd
syntax:max "if " sparcExpr " then " "{" sparcCmd "}" " else " "{" sparcCmd "}" : sparcCmd
syntax:max "while " sparcExpr " do " "{" sparcCmd "}" : sparcCmd

-- Parse the hook name as an identifier so `atom := e` remains an assignment.
syntax:max ident "(" term ")" : sparcCmd

end Silmaril.Semantics.SparcTso

namespace Silmaril.Semantics.While

namespace Quote

-- Let Lean postpone instance search as usual, with a hint at the operator.
scoped elab "parallelWhileInstance%" : term <= cls =>
  Elab.Term.mkInstMVar cls (some m!"\n∥ requires a parallel target. Use PProgram or default with pwhile%.")

/-- Hygienic syntax heads for the shared expander. The defaults use builders.
An adapter can instead emit constructors directly, including in patterns. -/
structure Heads where
  location : Ident → MacroM Term := fun x => withRef x do
    let .str .anonymous s := x.getId.eraseMacroScopes
      | Macro.throwError "use loc(t) for a qualified Lean name"
    `(Names.name $(quote s))
  val : MacroM Term := `(Value.val)
  var : MacroM Term := `(Value.var)
  bin : MacroM Term := `(Value.bin)
  lit : MacroM Term := `(Guard.lit)
  neg : MacroM Term := `(Guard.not)
  rel : MacroM Term := `(Guard.rel)
  conn : MacroM Term := `(Guard.conn)
  skip : MacroM Term := `(While.skip)
  fence : MacroM Term := `(Fence.fence)
  assign : Term → Term → MacroM Term := fun x e => `(While.atom (Assignment.assign $x $e))
  seq : MacroM Term := `(While.seq)
  par : MacroM Term := `(ParallelWhile.par (self := parallelWhileInstance%))
  ite : MacroM Term := `(While.ite)
  whileDo : MacroM Term := `(While.whileDo)

/-- Expand both sorts of expression without evaluating or sharing operands. -/
partial def expandExpr (h : Heads) (e : TSyntax `sparcExpr) : MacroM Term :=
  withRef e <| Macro.withIncRecDepth e do
    let go := expandExpr h
    match e with
    | `(sparcExpr| ($a)) => go a
    | `(sparcExpr| ‹$t›) => pure t
    | `(sparcExpr| $n:num) => `($(← h.val) $n)
    | `(sparcExpr| -$n:num) => `($(← h.val) (-$n))
    | `(sparcExpr| true) => `($(← h.lit) true)
    | `(sparcExpr| false) => `($(← h.lit) false)
    | `(sparcExpr| val($t)) => `($(← h.val) $t)
    | `(sparcExpr| loc($t)) => `($(← h.var) $t)
    | `(sparcExpr| $x:ident) => `($(← h.var) $(← h.location x))
    | `(sparcExpr| $a + $b) => `($(← h.bin) (· + ·) $(← go a) $(← go b))
    | `(sparcExpr| $a * $b) => `($(← h.bin) (· * ·) $(← go a) $(← go b))
    | `(sparcExpr| $a = $b) =>
      `($(← h.rel) (fun x y => decide (x = y)) $(← go a) $(← go b))
    | `(sparcExpr| $a < $b) =>
      `($(← h.rel) (fun x y => decide (x < y)) $(← go a) $(← go b))
    | `(sparcExpr| ¬ $a) => `($(← h.neg) $(← go a))
    | `(sparcExpr| $a ∧ $b) => `($(← h.conn) Bool.and $(← go a) $(← go b))
    | `(sparcExpr| $a ∨ $b) => `($(← h.conn) Bool.or $(← go a) $(← go b))
    | `(sparcExpr| bin($f, $a, $b)) => `($(← h.bin) $f $(← go a) $(← go b))
    | `(sparcExpr| rel($f, $a, $b)) => `($(← h.rel) $f $(← go a) $(← go b))
    | `(sparcExpr| conn($f, $a, $b)) => `($(← h.conn) $f $(← go a) $(← go b))
    | _ => Macro.throwUnsupported

/-- Expand commands through the capabilities used at each node. -/
partial def expandCmd (h : Heads) (c : TSyntax `sparcCmd) : MacroM Term :=
  withRef c <| Macro.withIncRecDepth c do
    let go := expandCmd h
    let expr := expandExpr h
    match c with
    | `(sparcCmd| ($a)) => go a
    | `(sparcCmd| ‹$t›) => pure t
    | `(sparcCmd| $hook:ident($t)) =>
      unless hook.getId.eraseMacroScopes == `atom do
        Macro.throwErrorAt hook "expected atom(t) for a command leaf"
      `(While.atom $t)
    | `(sparcCmd| skip) => h.skip
    | `(sparcCmd| fence) => h.fence
    | `(sparcCmd| $x:ident := $e) =>
      h.assign (← h.location x) (← expr e)
    | `(sparcCmd| loc($x) := $e) => h.assign x (← expr e)
    | `(sparcCmd| $a; $b) => `($(← h.seq) $(← go a) $(← go b))
    | `(sparcCmd| $a ∥ $b) =>
      withRef c.raw[1] `($(← h.par) $(← go a) $(← go b))
    | `(sparcCmd| if $b then { $a } else { $d }) =>
      `($(← h.ite) $(← expr b) $(← go a) $(← go d))
    | `(sparcCmd| while $b do { $a }) => `($(← h.whileDo) $(← expr b) $(← go a))
    | _ => Macro.throwUnsupported

end Quote

/-- Use the expected target, defaulting to sequential deep byte syntax. -/
scoped syntax (name := whileQuote) "while%[" sparcCmd "]" : term
/-- Like `while%`, with parallel deep byte syntax as the default. -/
scoped syntax (name := pwhileQuote) "pwhile%[" sparcCmd "]" : term

open Lean.Elab.Term in
@[term_elab whileQuote, term_elab pwhileQuote]
def elabWhileQuote : TermElab := fun stx expected? => do
  tryPostponeIfNoneOrMVar expected?
  let t ← Elab.liftMacroM <| Quote.expandCmd {} ⟨stx[1]⟩
  if let some target := expected? then
    unless ← isMVarApp target do
      return ← elabTerm t expected?
  let defaultType ← if stx.isOfKind ``pwhileQuote then
    `(PProgram String UInt8 Empty)
  else
    `(Program String UInt8 Empty)
  elabTerm (← `(($t : $defaultType))) expected?

end Silmaril.Semantics.While

end
