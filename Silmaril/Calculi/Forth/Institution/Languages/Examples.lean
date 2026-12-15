module

public import Silmaril.Calculi.Forth.Institution.Languages.Thms

/-! # A public dialect with two opcodes for copying the top cell -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution.Examples

open CategoryTheory

inductive Op where
  | copy | dup | pop

abbrev dialect : Alphabet := ⟨Nat, String, Op⟩

abbrev native : Presentation :=
  ⟨⟨Nat, String, StackOp⟩, ⟨fun _ => none, StackOp.apply, fun a => a != 0⟩⟩

def aliases : dialect ⟶ native.sig where
  atom := id
  name := id
  opcode
    | .copy | .dup => .dup
    | .pop => .drop

abbrev model := (Model.concrete Presentation.sig native).reduct aliases

theorem alias_eq : model.Sat legacy (.eq [.prim .copy] [.prim .dup]) := rfl

def copies (a : Nat) : Sentence dialect := .eq [.lit a, .prim .copy] [.lit a, .lit a]

theorem copies_sat (a : Nat) : model.Sat legacy (copies a) :=
  Set.ext fun ⟨s, _⟩ =>
    (model.mem_legacy_iff_of_run (n := 3) (o := .ok (a :: a :: s)) rfl).trans
      (model.mem_legacy_iff_of_run (n := 3) rfl).symm

theorem hidden_copies (a : Nat) : model.hidden.Sat legacy ((copies a).map hidden) :=
  (model.sat_hidden_iff _).mpr (copies_sat a)

/-- Copy followed by pop cannot be erased on arbitrary input stacks. -/
theorem copy_pop_fails : ¬ model.Sat legacy (.le [.prim .copy, .prim .pop] []) := by
  intro h
  have fault : ([], .error .underflow) ∈ model.behavior legacy [.prim .copy, .prim .pop] :=
    run_sound (n := 1) rfl
  cases (model.mem_legacy_iff_of_run (n := 1) (o := .ok []) rfl).mp (h fault)

end Silmaril.Calculi.Forth.Institution.Examples
