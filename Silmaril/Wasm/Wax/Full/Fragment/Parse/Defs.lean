module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.DecEq.Thms

@[expose] public section

/-! # Parser commutation for the Wax Core Fragment, against the full parser

The fragment parser `Wax.parseString` (#7679) and the full parser `Full.parseString` (#7751)
are independent transcriptions of `parser.mly`. On a source `s` they **commute through the
inclusion** when

  `Wax.parseString s = .ok m → ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m)`

(`ParserAgreesOn s`). The domain is exactly the sources the fragment parser accepts: no other
restriction is needed for this direction, and locations are compared through the retraction,
which ignores them. `ParserSound Full.parseString` (`Fragment.Thms`) is this property for every
source; it is not proved.

The converse direction, `ParserCompleteOn s`, says that a full parse which retracts into the
fragment is also accepted by the fragment parser with that result. It needs explicit source
restrictions, listed in `docs/projects/wasm-wax-fragment-inclusion.md` (for example non-ASCII
identifiers, which the full parser accepts and the fragment lexer rejects).

`checkParserAgrees` and `checkParserComplete` decide both properties on one source, by running
both parsers; their soundness is proved in `Thms.lean`. They are certificate checkers, used on
corpora, and do not prove the universal statements.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-- Soundness of the full parser on one fragment source. -/
def ParserAgreesOn (s : String) : Prop :=
  ∀ m, Wax.parseString s = .ok m →
    ∃ y, Full.parseString s = .ok y ∧ retractModule y = some (normModule m)

/-- Completeness of the fragment parser on one source whose full parse lies in the image. -/
def ParserCompleteOn (s : String) : Prop :=
  ∀ y x, Full.parseString s = .ok y → retractModule y = some x →
    ∃ m, Wax.parseString s = .ok m ∧ normModule m = x

/-- Decide `ParserAgreesOn s` by running both parsers. -/
def checkParserAgrees (s : String) : Bool :=
  match Wax.parseString s with
  | .error _ => true
  | .ok m =>
    match Full.parseString s with
    | .ok y => decide (retractModule y = some (normModule m))
    | .error _ => false

/-- Decide `ParserCompleteOn s` by running both parsers. -/
def checkParserComplete (s : String) : Bool :=
  match Full.parseString s with
  | .error _ => true
  | .ok y =>
    match retractModule y with
    | none => true
    | some x =>
      match Wax.parseString s with
      | .ok m => decide (normModule m = x)
      | .error _ => false

end Silmaril.Wasm.Wax.Full.Fragment
