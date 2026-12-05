module

import Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # Tests: owner-run parity (`checkOwnerParity`)

A combined output and two run references, from one lowering of a small module: a
field-level `#[if(p)]` (`h` typed `i64` / `i32`), then `f` with a statement-level
`#[if(p)]`. Run 0 takes the then-branches, run 1 the else-branches. The provenance is
stated by hand; each negative test changes one thing and must fail with its reason.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Tests

open Target Text

meta section

def lower (src : String) : List Text.ModuleField :=
  match frontEndString {} src with
  | .ok m => match Lower.lowerModule m {} with
    | .ok t => t.fields
    | .error _ => []
  | .error _ => []

def src : String :=
  "#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
  "fn f() -> i32 { #[if(p)] { 0; } #[else] { 1; } }\n"
def fields : List Text.ModuleField := lower src

-- The combined output: the then-branches from run 0, the else-branches from run 1, the
-- code outside from run 0.
def combined : List Piece := [.cond [.leaf 0] (some [.leaf 1]), .func 0 [(some 0, some (some 1))]]
-- Each run's reference: its own path lowered, the rest holes.
def ref0 : List Piece := [.cond [.leaf 0] (some [.hole]), .func 0 [(some 0, some none)]]
def ref1 : List Piece := [.cond [.hole] (some [.leaf 1]), .func 1 [(none, some (some 1))]]
def refs (r0 r1 : Option Reference) : Nat → Option Reference
  | 0 => r0 | 1 => r1 | _ => none

def fails (needle : String) : Except String Unit → Bool
  | .error m => (m.splitOn needle).length ≥ 2
  | .ok _ => false

#guard fields.length == 2

-- Complete, correct provenance passes.
#guard (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields combined) == .ok ()

-- A skipped piece: the provenance does not account for every field.
#guard fails "provenance does not account for every field"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields (combined.take 1))

-- A wrong owner: the else-branch attributed to run 0, whose reference has a hole there.
#guard fails "did not lower this piece itself"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond [.leaf 0] (some [.leaf 0]), .func 0 [(some 0, some (some 1))]])

-- A hole standing for a piece its run owns: run 1's reference marks its own else-branch
-- as a hole.
#guard fails "did not lower this piece itself"
  (checkOwnerParity (refs (some (fields, ref0))
    (some (fields, [.cond [.hole] (some [.hole]), .func 1 [(none, some (some 1))]]))) fields combined)

-- A missing run.
#guard fails "no reference lowering for run 1"
  (checkOwnerParity (refs (some (fields, ref0)) none) fields combined)

-- Swapped pieces: run 1's reference has the branches' contents swapped.
def swapped : List Text.ModuleField := fields.map fun
  | .moduleIf c t (some e) => .moduleIf c e (some t)
  | f => f
#guard fails "differs from run 1's reference"
  (checkOwnerParity (refs (some (fields, ref0)) (some (swapped, ref1))) fields combined)

-- A hole in the combined output.
#guard fails "a hole in the combined output"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond [.leaf 0] (some [.hole]), .func 0 [(some 0, some (some 1))]])

-- A statement branch attributed to the wrong run: the then-branch to run 1, whose
-- reference has a hole there.
#guard fails "did not lower this branch itself"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond [.leaf 0] (some [.leaf 1]), .func 0 [(some 1, some (some 1))]])

-- A statement branch that differs from its owner's: run 1's reference lowers `2` there.
def fields2 : List Text.ModuleField :=
  lower ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
    "fn f() -> i32 { #[if(p)] { 0; } #[else] { 2; } }\n")
#guard fails "conditional 0: differs from run 1's reference"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields2, ref1))) fields combined)

-- The code outside the statement branches is compared with the function's own run: a
-- reference whose function differs outside the branches (here its signature) fails.
def fields3 : List Text.ModuleField :=
  lower ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
    "fn f(x: i32) -> i32 { #[if(p)] { 0; } #[else] { 1; } }\n")
#guard fields3.length == 2
#guard fails "the code outside the statement branches differs from run 0's reference"
  (checkOwnerParity (refs (some (fields3, ref0)) (some (fields, ref1))) fields combined)

end

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Tests
