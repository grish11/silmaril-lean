module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests

/-! # Fixtures for the declarative judgement and the metadata checks

* **Declarative typing by computation.** `checkSeq_iff` turns a run of the checker into a
  `SeqT` derivation (the `example`s), and a rejection into the absence of any derivation
  with that result.
* **Metadata.** The reference module of `tests/wax-full/encode/module.wat` has hints on
  `br_if`, `call` and `call_ref`, and a compilation priority. Its metadata is accepted,
  and every hint is placed by `Target.attachHints`. Each negative variant breaks one rule.
  The payload's validity verdict is unchanged throughout.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.DeclTests

open Target

theorem default_sub_refl (C : Ctx) (h : C.sub = fun a b => a == b) (t : BValType) :
    C.sub t t = true := by
  simp [h]

/-- Locals `[i64 i64 i64 i64]`, default (syntactic) subtyping. -/
def wideCtx : Ctx := { locals := #[.i64, .i64, .i64, .i64] }

def wideSeq : List BInstr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .add128, .mulWide .signed, .drop]

/-- A wide-arithmetic sequence, typed declaratively by running the checker. -/
example : SeqT wideCtx #[true, true, true, true] wideSeq [] [.i64] #[true, true, true, true] :=
  (checkSeq_iff (default_sub_refl wideCtx rfl) (by decide)).mp rfl

/-- `br_if` and `local.tee` inside a label, from a non-empty stack: the frame is kept. -/
def brCtx : Ctx := { locals := #[.i32], labels := [[.i64]] }

example : SeqT brCtx #[false] [.const (.i64 7), .const (.i32 1), .localTee 0, .brIf 0]
    [.f32] [.f32, .i64] #[true] :=
  (checkSeq_iff (default_sub_refl brCtx rfl) (by decide)).mp rfl

/-- A rejected sequence has no declarative type with any result. -/
example (ys : List BValType) (ι' : Init) :
    ¬ SeqT wideCtx #[true, true, true, true] [.localGet 0, .add128] [] ys ι' := by
  rw [← checkSeq_iff (default_sub_refl wideCtx rfl) (by decide)]
  intro h; cases h

meta section

def ok? (e : Except String Unit) : Bool := e.toBool

open Binary.ModuleTests in
def withMeta (hs : List (Nat × Hints Nat)) : Output :=
  { fixture with metadata := { fixture.metadata with code := [(0, { hints := hs })] } }

#guard ok? (checkMetadata Binary.ModuleTests.fixture)
-- Every accepted hint is placed.
#guard Binary.ModuleTests.fixture.metadata.code.all fun (k, cm) =>
  match Binary.ModuleTests.payload.code[k]? with
  | some c => (attachHints cm.hints c.body).toBool
  | none => false
-- A branch hint on `call`, a call-target hint on a direct `call`.
#guard !ok? (checkMetadata (withMeta [(15, { branch := some true })]))
#guard !ok? (checkMetadata (withMeta [(15, { targets := some [(2, 50)] })]))
-- Call targets over 100 %, or naming an unknown function.
#guard !ok? (checkMetadata (withMeta [(20, { targets := some [(2, 75), (0, 30)] })]))
#guard !ok? (checkMetadata (withMeta [(20, { targets := some [(9, 10)] })]))
#guard ok? (checkMetadata (withMeta [(20, { targets := some [(2, 75), (0, 25)] })]))
-- An ordinal past the end of the body, two hints at one ordinal.
#guard !ok? (checkMetadata (withMeta [(99, { freq := some 3 })]))
#guard !ok? (checkMetadata (withMeta [(4, { branch := some true }), (4, { freq := some 1 })]))
-- Metadata for a missing function, and a hint left inside the payload.
#guard !ok? (checkMetadata { Binary.ModuleTests.fixture with
  metadata := { code := [(7, {})] } })
#guard !ok? (checkMetadata { Binary.ModuleTests.fixture with
  payload := { Binary.ModuleTests.payload with
    code := [⟨[], [.hinted { branch := some true } (.brIf 0)]⟩] } })
-- The validity verdict ignores the metadata.
#guard match (checkOutput (withMeta [(99, {})])).validity with | .ok => true | _ => false

end

end Silmaril.Wasm.Wax.Full.Validate.DeclTests
