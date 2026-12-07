module

public import Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords.Defs

/-! # Fixed positional-or-keyword formals and checked collectors

This binder receives already evaluated explicit arguments. It does not
merge `**` operands, evaluate defaults, allocate a dictionary, or enter a
function. Defaults are the saved immutable integer suffix of the reached
function; this profile has no positional-only or keyword-only formals. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Call.FixedKeywordCollector

structure Signature where
  name : String
  fixed : List String
  defaults : List Int
  collectPositionals : Bool
  deriving DecidableEq, Repr

structure Actuals where
  positionals : List Value
  keywords : List (String × Value)

structure Bound where
  fixed : List Value
  positionalTail : List Value
  excess : List (String × Value)

def diagnostic (signature : Signature) (message : String) : Failure :=
  .defined (.raisedInstance (.message .typeError (Core.Text.ofString s!"{signature.name}() {message}")))

def missingNames : List String → String
  | [] => ""
  | [name] => s!"'{name}'"
  | [first, second] => s!"'{first}' and '{second}'"
  | names => String.intercalate ", " ((names.dropLast.map fun name => s!"'{name}'") ++
      [s!"and '{names.getLast?.getD ""}'"])

def bind (signature : Signature) (actuals : Actuals) : Except Failure Bound := do
  let maximum := signature.fixed.length
  let minimum := maximum - signature.defaults.length
  let count := actuals.positionals.length
  unless decide (signature.defaults.length ≤ maximum ∧ signature.fixed.Nodup ∧
      (actuals.keywords.map Prod.fst).Nodup) do throw .unsupportedPreparedCall
  let positional := signature.fixed.zip actuals.positionals
  if let some (duplicate, _) := actuals.keywords.find? (fun item => (positional.lookup item.1).isSome) then
    throw (diagnostic signature s!"got multiple values for argument '{duplicate}'")
  if !signature.collectPositionals && maximum < count then
    let arity := if minimum == maximum then s!"{maximum}" else s!"from {minimum} to {maximum}"
    let kind := if minimum == maximum && maximum == 1 then "argument" else "arguments"
    let verb := if count == 1 then "was" else "were"
    throw (diagnostic signature s!"takes {arity} positional {kind} but {count} {verb} given")
  let (named, excess) := actuals.keywords.partition (fun item => signature.fixed.contains item.1)
  let slots := IntegerKeywords.slots signature.fixed (signature.defaults.map Value.int)
  let reached := slots.map fun slot => (slot.1, IntegerKeywords.slotValue (positional ++ named) slot)
  let missing := (reached.filter fun pair => pair.2.isNone).map Prod.fst
  unless missing.isEmpty do
    let plural := if missing.length == 1 then "argument" else "arguments"
    throw (diagnostic signature s!"missing {missing.length} required positional {plural}: {missingNames missing}")
  let some fixed := reached.mapM Prod.snd | throw .unsupportedPreparedCall
  return ⟨fixed, actuals.positionals.drop maximum, excess⟩

end Silmaril.Languages.Python.Core.Closure.Call.FixedKeywordCollector
