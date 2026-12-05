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

-- The combined output: the then-sides from run 0, the else-sides from run 1, the code
-- outside from run 0 (the primary run, owning the top level).
def combined : List Piece :=
  [.cond (some 0, [.leaf 0]) (some (some 1, [.leaf 1])), .func 0 [.node (some 0, []) (some (some 1, []))]]
-- Each run's reference: its own path lowered by itself, the rest holes.
def ref0 : List Piece :=
  [.cond (some 0, [.leaf 0]) (some (none, [])), .func 0 [.node (some 0, []) (some (none, []))]]
def ref1 : List Piece :=
  [.cond (none, []) (some (some 1, [.leaf 1])), .func 1 [.node (none, []) (some (some 1, []))]]
def refs (r0 r1 : Option Reference) (r2 : Option Reference := none) : Nat → Option Reference
  | 0 => r0 | 1 => r1 | 2 => r2 | _ => none

def fails (needle : String) : Except String Unit → Bool
  | .error m => (m.splitOn needle).length ≥ 2
  | .ok _ => false
def passes : Except String Unit → Bool
  | .ok _ => true
  | .error _ => false

#guard fields.length == 2

-- Complete, correct provenance passes.
#guard passes (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields combined)

-- A skipped piece: the provenance does not account for every field.
#guard fails "provenance does not account for every field"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields (combined.take 1))

-- The scope comes from the plan: a field inside the else-side owned by run 1 cannot be
-- attributed to run 0.
#guard fails "attributed to run 0 inside a scope owned by run 1"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond (some 0, [.leaf 0]) (some (some 1, [.leaf 0])), .func 0 [.node (some 0, []) (some (some 1, []))]])

-- A wrong side owner: the else-side attributed to run 0, whose reference has a hole there.
#guard fails "run 0's reference has a hole or another run's else-side at field 0"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond (some 0, [.leaf 0]) (some (some 0, [.leaf 0])), .func 0 [.node (some 0, []) (some (some 1, []))]])

-- A leaf cannot cover a conditional, or a function holding statement conditionals.
#guard fails "a leaf cannot cover a conditional"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.leaf 0, .func 0 [.node (some 0, []) (some (some 1, []))]])
#guard fails "a leaf cannot cover a function holding statement conditionals"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond (some 0, [.leaf 0]) (some (some 1, [.leaf 1])), .leaf 0])

-- A hole standing for a piece its run owns: run 1's reference marks its own else-side's
-- field as a hole.
#guard fails "did not lower this piece itself"
  (checkOwnerParity (refs (some (fields, ref0))
    (some (fields, [.cond (none, []) (some (some 1, [.hole])), .func 1 [.node (none, []) (some (some 1, []))]])))
    fields combined)

-- A missing run.
#guard fails "no reference lowering for run 1"
  (checkOwnerParity (refs (some (fields, ref0)) none) fields combined)

-- Swapped pieces: run 1's reference has the sides' contents swapped.
def swapped : List Text.ModuleField := fields.map fun
  | .moduleIf c t (some e) => .moduleIf c e (some t)
  | f => f
#guard fails "differs from run 1's reference"
  (checkOwnerParity (refs (some (fields, ref0)) (some (swapped, ref1))) fields combined)

-- A hole in the combined output.
#guard fails "a hole in the combined output"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond (some 0, [.leaf 0]) (some (none, [])), .func 0 [.node (some 0, []) (some (some 1, []))]])

-- A statement side attributed to the wrong run: the then-side to run 1, whose reference
-- has a hole there.
#guard fails "run 1's reference did not select the side at (0, true) on this path"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields, ref1))) fields
    [.cond (some 0, [.leaf 0]) (some (some 1, [.leaf 1])), .func 0 [.node (some 1, []) (some (some 1, []))]])

-- A statement side that differs from its owner's: run 1's reference lowers `2` there.
def fields2 : List Text.ModuleField :=
  lower ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
    "fn f() -> i32 { #[if(p)] { 0; } #[else] { 2; } }\n")
#guard fails "differs from run 1's reference"
  (checkOwnerParity (refs (some (fields, ref0)) (some (fields2, ref1))) fields combined)

-- The code outside the statement conditionals is compared with the function's own run:
-- a reference whose function differs outside them (here its signature) fails.
def fields3 : List Text.ModuleField :=
  lower ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
    "fn f(x: i32) -> i32 { #[if(p)] { 0; } #[else] { 1; } }\n")
#guard fields3.length == 2
#guard fails "the code outside the statement conditionals differs from run 0's reference"
  (checkOwnerParity (refs (some (fields3, ref0)) (some (fields, ref1))) fields combined)

/-! Empty sides and foreign sides. `#[if(p)] {} #[else] { fn h() {} }`: the then-side is
empty, owned by run 0; the else-side by run 1. An empty side is still checked against
its owner's reference: the owner must have lowered it itself. -/

def fieldsE : List Text.ModuleField := lower "#[if(p)] {}\n#[else] { fn h() {} }\n"
def combinedE : List Piece := [.cond (some 0, []) (some (some 1, [.leaf 1]))]
def refE (thenOwn elseOwn : Option Nat) (elsePieces : List Piece) : List Piece :=
  [.cond (thenOwn, []) (some (elseOwn, elsePieces))]
#guard fieldsE.length == 1
#guard passes (checkOwnerParity
  (refs (some (fieldsE, refE (some 0) none [])) (some (fieldsE, refE none (some 1) [.leaf 1])))
  fieldsE combinedE)
-- Run 0's reference has a hole where it owns the (empty) then-side.
#guard fails "run 0's reference has a hole or another run's then-side at field 0"
  (checkOwnerParity
    (refs (some (fieldsE, refE none none [])) (some (fieldsE, refE none (some 1) [.leaf 1])))
    fieldsE combinedE)
-- Run 0's reference attributes the then-side to another run.
#guard fails "run 0's reference has a hole or another run's then-side at field 0"
  (checkOwnerParity
    (refs (some (fieldsE, refE (some 1) none [])) (some (fieldsE, refE none (some 1) [.leaf 1])))
    fieldsE combinedE)
-- Run 1's reference attributes its else-side to run 0 (a foreign side).
#guard fails "run 1's reference has a hole or another run's else-side at field 0"
  (checkOwnerParity
    (refs (some (fieldsE, refE (some 0) none [])) (some (fieldsE, refE none (some 0) [.leaf 1])))
    fieldsE combinedE)

-- An empty side whose owner has no reference at all (a missing run) fails.
#guard fails "no reference lowering for run 0"
  (checkOwnerParity (refs none (some (fieldsE, refE none (some 1) [.leaf 1]))) fieldsE combinedE)

-- Sibling alignment: the owner's reference must have the same statement conditionals at
-- the level as the combined output. Here run 1's reference has an extra sibling before
-- the conditional, so ordinal 0 would name another node.
def fieldsSib : List Text.ModuleField :=
  lower ("#[if(p)] { fn h() -> i64 { 1; } }\n#[else] { fn h() -> i32 { 1; } }\n" ++
    "fn f() -> i32 { #[if(q)] { _ = 2; } #[if(p)] { 0; } #[else] { 1; } }\n")
#guard fieldsSib.length == 2
#guard fails "run 1's reference has 2 statement conditionals at this level, the combined output 1"
  (checkOwnerParity (refs (some (fields, ref0))
    (some (fieldsSib, [.cond (none, []) (some (some 1, [.leaf 1])),
                       .func 1 [.node (none, []) none, .node (none, []) (some (some 1, []))]])))
    fields combined)

/-! Nested statement-level conditionals: `#[if(p)] { #[if(q)] { 1; } #[else] { 2; } }
#[else] { 3; }`. The outer then-side is owned by run 0, its nested else-side by run 1,
the outer else-side by run 2: split owners inside one side. -/

def srcN (inner : String) : String :=
  s!"fn f(x: i32) -> i32 \{ #[if(p)] \{ #[if(q)] \{ 1; } #[else] \{ {inner}; } } #[else] \{ 3; } }\n"
def fieldsN : List Text.ModuleField := lower (srcN "2")
def combinedN : List Piece :=
  [.func 0 [.node (some 0, [.node (some 0, []) (some (some 1, []))]) (some (some 2, []))]]
def refN0 : List Piece :=
  [.func 0 [.node (some 0, [.node (some 0, []) (some (none, []))]) (some (none, []))]]
def refN1 : List Piece :=
  [.func 1 [.node (some 1, [.node (none, []) (some (some 1, []))]) (some (none, []))]]
def refN2 : List Piece := [.func 2 [.node (none, []) (some (some 2, []))]]
-- Run 2's reference, its outer then-side a hole: emptied, so the nested node is gone.
-- Addresses stay stable: the outer else-side is still statement 0, side else.
def holeThen : List Text.ModuleField → List Text.ModuleField := List.map fun
  | .func id ty ls b ex pr => .func id ty ls (b.map fun
      | .ifAnnotation c _ e => .ifAnnotation c [] e
      | i => i) ex pr
  | f => f
def refsN (r0 r1 : List Text.ModuleField) : Nat → Option Reference :=
  refs (some (r0, refN0)) (some (r1, refN1)) (some (holeThen fieldsN, refN2))

#guard fieldsN.length == 1
-- Split owners inside one side pass, through a reference with a hole.
#guard passes (checkOwnerParity (refsN fieldsN fieldsN) fieldsN combinedN)
-- Only the current side's shell is compared with its owner: run 0's reference may differ
-- inside the nested else-side it does not own.
#guard passes (checkOwnerParity (refsN (lower (srcN "5")) fieldsN) fieldsN combinedN)
-- The nested else-side is compared with its owner, run 1.
#guard fails "statement [(0, true), (0, false)]: differs from run 1's reference"
  (checkOwnerParity (refsN fieldsN (lower (srcN "5"))) fieldsN combinedN)
-- A nested side attributed to the wrong run: run 0's reference has a hole there.
#guard fails "run 0's reference did not select the side at (0, false) on this path"
  (checkOwnerParity (refsN fieldsN fieldsN) fieldsN
    [.func 0 [.node (some 0, [.node (some 0, []) (some (some 0, []))]) (some (some 2, []))]])
-- Statement navigation checks the ancestors: run 1's reference claims the nested
-- else-side but not the outer then-side containing it.
#guard fails "run 1's reference did not select the side at (0, true) on this path"
  (checkOwnerParity
    (refs (some (fieldsN, refN0))
      (some (fieldsN, [.func 1 [.node (none, [.node (none, []) (some (some 1, []))]) (some (none, []))]]))
      (some (holeThen fieldsN, refN2)))
    fieldsN combinedN)
-- Missing nested provenance: the nested node is not accounted for.
#guard fails "1 statement conditionals at this level but 0 provenance nodes"
  (checkOwnerParity (refsN fieldsN fieldsN) fieldsN
    [.func 0 [.node (some 0, []) (some (some 2, []))]])

end

end Silmaril.Wasm.Wax.Full.Pipeline.Provenance.Tests
