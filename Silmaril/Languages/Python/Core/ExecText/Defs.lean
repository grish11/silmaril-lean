module

public import Silmaril.Languages.Python.Core.EvalText.Defs
public import Silmaril.Languages.Python.Core.Module.Dictionary.Defs

/-! # Stock exec text with explicit globals

This profile accepts blank lines, pass and unindented assignments of a
decimal literal or a name to a name. Check the entire text before any
assignment. The namespace is also the locals dictionary and has an
existing None-valued builtins entry at entry to the suite.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.ExecText

open Silmaril.Languages.Python.Core.Module

inductive Source where
  | integer (value : Nat)
  | name (value : Text)
  deriving DecidableEq, Repr

structure Assignment where
  target : Text
  source : Source
  deriving DecidableEq, Repr

def reserved : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break",
    "class", "continue", "def", "del", "elif", "else", "except", "finally",
    "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal",
    "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "__debug__"]

def name? (value : String) : Option Text := do
  let first :: rest := value.toList | none
  let start := fun (c : Char) => c.isAlpha || c == '_'
  if start first && rest.all (fun c => start c || c.isDigit) && !reserved.contains value then
    some (Text.ofString value)
  else none

def line? (line : String) : Option (Option Assignment) := do
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then return none
  if line.startsWith " " || line.startsWith "\t" then none
  else if trimmed == "pass" then some none
  else
    let [lhs, rhs] := trimmed.splitOn "=" | none
    let target ← name? lhs.trimAscii.toString
    let value := rhs.trimAscii.toString
    let source ← match EvalText.check (Text.ofString value) with
      | some (.integer number) => some (.integer number)
      | _ => (name? value).map .name
    return some ⟨target, source⟩

/-- Restrict lexical input to printable ASCII, tab and newline. None means
the text is outside the profile, with no claim about Python syntax errors. -/
def check (source : Text) : Option (List Assignment) := do
  unless source.points.all (fun point => point == 9 || point == 10 || (32 ≤ point && point ≤ 126)) do
    none
  let input := String.ofList (source.points.map (fun point => Char.ofNat point.toNat))
  let lines ← (input.splitOn "\n").mapM line?
  return lines.filterMap id

/-- Lookup reads the current entries. The captured None builtins policy
continues to apply if the suite itself replaces the __builtins__ entry.
A missing name leaves the entries reached by all earlier writes. -/
def run (entries : List Dictionary.Entry) : List Assignment → Bool × List Dictionary.Entry
  | [] => (true, entries)
  | assignment :: rest =>
    let value := match assignment.source with
      | .integer number => some (TupleDispatch.Element.int (Int.ofNat number))
      | .name name => Dictionary.lookup entries (.text name)
    match value with
    | some value => run (Dictionary.insert (.text assignment.target, value) entries) rest
    | none => (false, entries)

end Silmaril.Languages.Python.Core.ExecText
