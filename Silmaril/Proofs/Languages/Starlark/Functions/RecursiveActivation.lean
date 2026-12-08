module

public import Silmaril.Languages.Starlark.Functions.RecursiveActivation.Defs
public import Silmaril.Languages.Starlark.Functions.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.RecursiveActivation

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions

/-- Reserving a high permit never removes a declaration mark. -/
theorem preserves_mark {size code permit : Nat} {available : List DeclarationId}
    (codeBound : code < size) (high : 2 * size ≤ permit) :
    size + code ∈ withoutDeclaration available permit ↔ size + code ∈ available := by
  rw [mem_withoutDeclaration]
  exact ⟨And.left, fun h => ⟨h, by omega⟩⟩

theorem consumes_permit {size permit : Nat} {available : List DeclarationId}
    (high : 2 * size ≤ permit) (member : permit ∈ available) :
    ((withoutDeclaration available permit).filter (fun p => 2 * size ≤ p)).length <
      (available.filter (fun p => 2 * size ≤ p)).length := by
  have same : (withoutDeclaration available permit).filter (fun p => 2 * size ≤ p) =
      withoutDeclaration (available.filter (fun p => 2 * size ≤ p)) permit := by
    simp [withoutDeclaration, List.filter_filter, Bool.and_comm]
  rw [same]
  exact withoutDeclaration_length_lt (by simp [List.mem_filter, member, high])

theorem prepares {program : Program} {available : List DeclarationId} {actual : Actual}
    {state packed : State} {address : Address} {closure : Closure} {declaration : Declaration}
    {permit : {p : Nat // p ∈ available}} {bound : BoundArguments} {assigned : List (Binding × Value)}
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (allowed : activationPermit program.size available closure.declaration = .ok permit)
    (binding : declaration.bind closure.defaults actual = .ok bound)
    (packing : packArgs declaration.signature bound state = .ok assigned packed) :
    prepareExpanded program available actual (.function address) state =
      .ok (.closure ⟨permit.val, permit.property, declaration.body⟩)
        (activate packed declaration closure.captures assigned) := by
  simp only [prepareExpanded, bind, EStateM.bind, cell, linked, allowed, binding, packing, fromExcept,
    pure, EStateM.pure]

theorem rejects_before_binding {program : Program} {available : List DeclarationId} {actual : Actual}
    {state : State} {address : Address} {closure : Closure} {declaration : Declaration} {fault : Error}
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (denied : activationPermit program.size available closure.declaration = .error fault) :
    prepareExpanded program available actual (.function address) state = .error fault state := by
  simp only [prepareExpanded, bind, EStateM.bind, cell, linked, denied, fromExcept]
  rfl

end Silmaril.Proofs.Languages.Starlark.Functions.RecursiveActivation
