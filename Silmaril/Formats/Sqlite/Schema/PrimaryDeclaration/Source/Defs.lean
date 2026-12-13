module

public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs
public import Silmaril.Formats.Sqlite.Sql.Keywords.Defs

/-! Token expectations for a candidate table constraint. The candidate
determines the widths to inspect. All spelling and layout come from the input. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Source

open Silmaril.SQLite.Relational (Key Column Affinity)
open Silmaril.SQLite.Relational.Resolved

inductive Atom where
  | word (text : String)
  | name (text : String)
  | mark (c : Char)
  | ascending

def columnAtoms (col : Column Affinity .strict) : List Atom :=
  let .strict ty := col.type
  [.name col.name, .word (File.LeafCatalog.typeName ty)] ++
    if col.notNull then [.word "NOT", .word "NULL"] else []

def termAtoms (term : Ordered String) : List Atom :=
  [.name term.value, if term.direction = .desc then .word "DESC" else .ascending]

/-- Inline syntax cannot occupy the trailing table constraint slot.
Column and term lists keep their independent orders. -/
def atoms (owner : String) (cols : InlinePrimary.Columns) (tree : TreeKind)
    (terms : Key (Ordered String)) : List Atom :=
  [.word "CREATE", .word "TABLE", .name owner, .mark '('] ++
    cols.flatMap (fun col => columnAtoms col ++ [.mark ',']) ++
    [.word "PRIMARY", .word "KEY", .mark '('] ++
    List.intercalate [.mark ','] (terms.columns.map termAtoms) ++
    [.mark ')', .mark ')', .word "STRICT"] ++
    if tree = .index then [.mark ',', .word "WITHOUT", .word "ROWID"] else []

def Atom.wordLike : Atom → Bool
  | .mark _ => false
  | _ => true

/-- Width hints do not certify contents. Omitted ASC consumes no spelling. -/
def Atom.width (a : Atom) (next : Option Char) : Nat :=
  match a with
  | .word w => w.length
  | .name n => n.length + (if next = some '"' then 2 else 0)
  | .mark _ => 1
  | .ascending => if next.map Char.toLower = some 'a' then 3 else 0

/-- Identifiers retain exact case, even when the resolver later folds them.
The shared simple-name check precludes embedded quotes and delimiters. -/
def Atom.spelled (a : Atom) (raw : List Char) : Bool :=
  match a with
  | .word w => raw.map Char.toLower == nameKey w
  | .name n => File.LeafCatalog.identifier n &&
      (raw == ('"' :: n.toList ++ ['"']) ||
        (raw == n.toList && !Sql.Keywords.recognizesString n))
  | .mark c => raw == [c]
  | .ascending => raw.isEmpty || raw.map Char.toLower == nameKey "ASC"

/-- Unmodified gaps and lexemes, including the final remainder. -/
inductive Trace where
  | endOfInput (trailing : List Char)
  | step (gap raw : List Char) (rest : Trace)

def capture : List Atom → List Char → Trace
  | [], input => .endOfInput input
  | a :: more, input =>
    let body := input.dropWhile Char.isWhitespace
    let n := a.width body.head?
    .step (input.takeWhile Char.isWhitespace) (body.take n) (capture more (body.drop n))

def Trace.chars : Trace → List Char
  | .endOfInput trailing => trailing
  | .step gap raw rest => gap ++ (raw ++ rest.chars)

/-- Require a gap between word-like tokens, including quoted names.
Only whitespace may remain at the end. -/
def Trace.fits : Trace → Bool → List Atom → Bool
  | .endOfInput trailing, _, [] => trailing.all Char.isWhitespace
  | .step gap raw rest, prev, a :: more =>
    gap.all Char.isWhitespace && a.spelled raw &&
      (!(prev && a.wordLike) || raw.isEmpty || !gap.isEmpty) &&
      rest.fits a.wordLike more
  | _, _, _ => false

/-- Exact consumption as a relation on the original characters. Each
step accounts for one entire token slot and its preceding whitespace. -/
inductive Covers : Bool → List Atom → List Char → Prop where
  | done {prev tail} : tail.all Char.isWhitespace = true → Covers prev [] tail
  | step {prev a more gap raw rest} :
      gap.all Char.isWhitespace = true → a.spelled raw = true →
      (prev = true → a.wordLike = true → raw ≠ [] → gap ≠ []) →
      Covers a.wordLike more rest → Covers prev (a :: more) (gap ++ (raw ++ rest))

end Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Source
