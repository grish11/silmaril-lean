module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl

public section

/-! # Declarative typing versus the executable checker

The checker's acceptance (`checkSeq`) and the declarative judgement (`SeqT`) are separate
definitions. This module relates them on straight-line code from a reachable stack.

| Fragment | Direction | Condition | Theorem |
| --- | --- | --- | --- |
| `fragF1`: fixed-type (`HasType`, `plainType?`), `nop`, `drop`, `select`, `local.*`, `br_if`, `ref.is_null`, `ref.as_non_null` | sound: acceptance ⇒ `SeqT` | none | `checkSeq_sound` |
| `fragF0`: `fragF1` without `select`, `ref.is_null`, `ref.as_non_null` | complete: `SeqT` ⇒ acceptance with the same result | `C.sub` reflexive | `checkSeq_complete` |
| `fragF0` | exact: acceptance with result `ys` ⇔ `SeqT … ys` | `C.sub` reflexive | `checkSeq_iff` |

Both conditions are necessary:
- Without reflexivity, completeness fails (`complete_needs_refl`): the declarative
  judgement matches a type with itself, and the checker asks `C.sub`.
- On `fragF1`, the exact form fails even for a reflexive `sub` (`exact_fails_F1`):
  `ref.as_non_null` lets the declarative judgement pick a supertype, while the checker
  computes the principal, more precise type. Completeness there must be stated up to
  subtyping of the result stack. That needs `C.sub` transitive and stable under removing
  nullability; it is not proved yet.

Not covered yet:
- unreachable code (the polymorphic stack);
- the stack-polymorphic instructions;
- the other `br_on_*` instructions, the conversions and the descriptor casts;
- structured control.

Those rules are in `SeqT` already; the theorems relating them to the checker are the next
increment.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkSeq_sound {C : Ctx} {is : List BInstr} (hf : ∀ i ∈ is, fragF1 i = true)
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_sound hf h

theorem checkSeq_complete {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {is : List BInstr}
    (hf : ∀ i ∈ is, fragF0 i = true) {ι ι' : Init} {xs ys : List BValType}
    (h : SeqT C ι is xs ys ι') : checkSeq C (stOf xs ι) is = .ok (stOf ys ι') :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_complete hrefl hf h

theorem fragF1_of_fragF0 {i : BInstr} (h : fragF0 i = true) : fragF1 i = true := by
  simp [fragF1, h]

theorem checkSeq_iff {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {is : List BInstr}
    (hf : ∀ i ∈ is, fragF0 i = true) {ι ι' : Init} {xs ys : List BValType} :
    checkSeq C (stOf xs ι) is = .ok (stOf ys ι') ↔ SeqT C ι is xs ys ι' := by
  refine ⟨fun h => ?_, checkSeq_complete hrefl hf⟩
  obtain ⟨ys', ι'', he, ht⟩ := checkSeq_sound (fun i hi => fragF1_of_fragF0 (hf i hi)) h
  obtain ⟨rfl, rfl⟩ := Proofs.Wasm.Wax.Full.Compile.Validate.stOf_inj he; exact ht

/-- Completeness needs a reflexive `C.sub`: a typed `fragF0` sequence the checker rejects. -/
theorem complete_needs_refl :
    (∀ i ∈ irreflSeq, fragF0 i = true) ∧ SeqT irreflCtx #[false] irreflSeq [] [] #[true] ∧
      ∀ s, checkSeq irreflCtx (stOf [] #[false]) irreflSeq ≠ .ok s :=
  ⟨by decide, Proofs.Wasm.Wax.Full.Compile.Validate.irrefl_seqT,
    Proofs.Wasm.Wax.Full.Compile.Validate.irrefl_rejected⟩

/-- On `fragF1` the exact correspondence fails for a reflexive `sub`: `ref.as_non_null` has
a declarative type the checker does not return (it returns the principal one). -/
theorem exact_fails_F1 :
    (∀ t, eqAnyCtx.sub t t = true) ∧
    SeqT eqAnyCtx #[] [.refAsNonNull] [.ref ⟨true, .eq⟩] [.ref ⟨false, .any⟩] #[] ∧
    checkSeq eqAnyCtx (stOf [.ref ⟨true, .eq⟩] #[]) [.refAsNonNull] ≠
      .ok (stOf [.ref ⟨false, .any⟩] #[]) := by
  refine ⟨Proofs.Wasm.Wax.Full.Compile.Validate.eqAnyCtx_refl,
    Proofs.Wasm.Wax.Full.Compile.Validate.eqAny_seqT, ?_⟩
  rw [Proofs.Wasm.Wax.Full.Compile.Validate.eqAny_principal]
  intro h; cases h

end Silmaril.Wasm.Wax.Full.Validate
