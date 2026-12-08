module

public import Silmaril.Languages.Starlark.Functions.RecursiveActivation.Defs
public import Silmaril.Languages.Starlark.Functions.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.RecursiveActivation

public section

namespace Silmaril.Languages.Starlark.Functions.RecursiveActivation

open Lists

theorem seed_empty (size : Nat) (limit : Fin 65) : seed size ⟨[], limit⟩ = List.range size := by
  simp [seed]

theorem preserves_mark {size code permit : Nat} {available : List DeclarationId}
    (codeBound : code < size) (high : 2 * size ≤ permit) :
    size + code ∈ withoutDeclaration available permit ↔ size + code ∈ available :=
  Proofs.Languages.Starlark.Functions.RecursiveActivation.preserves_mark codeBound high

/-- A nested marked activation strictly decreases the remaining marked depth.
The continuation of the caller retains its own unchanged list of permits. -/
theorem consumes_permit {size permit : Nat} {available : List DeclarationId}
    (high : 2 * size ≤ permit) (member : permit ∈ available) :
    ((withoutDeclaration available permit).filter (fun p => 2 * size ≤ p)).length <
      (available.filter (fun p => 2 * size ≤ p)).length :=
  Proofs.Languages.Starlark.Functions.RecursiveActivation.consumes_permit high member

/-- The call permit selects a continuation, not a new code or closure identity.
Defaults, arguments, captures and fresh local allocation use the ordinary path. -/
theorem prepares {program : Program} {available : List DeclarationId} {actual : Actual}
    {state packed : State} {address : Address} {closure : Closure} {declaration : Declaration}
    {permit : {p : Nat // p ∈ available}} {bound : BoundArguments} {assigned : List (Binding × Lists.Value)}
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (allowed : activationPermit program.size available closure.declaration = .ok permit)
    (binding : declaration.bind closure.defaults actual = .ok bound)
    (packing : packArgs declaration.signature bound state = .ok assigned packed) :
    prepareExpanded program available actual (.function address) state =
      .ok (.closure ⟨permit.val, permit.property, declaration.body⟩)
        (activate packed declaration closure.captures assigned) :=
  Proofs.Languages.Starlark.Functions.RecursiveActivation.prepares cell linked allowed binding packing

theorem rejects_before_binding {program : Program} {available : List DeclarationId} {actual : Actual}
    {state : State} {address : Address} {closure : Closure} {declaration : Declaration} {fault : Error}
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (denied : activationPermit program.size available closure.declaration = .error fault) :
    prepareExpanded program available actual (.function address) state = .error fault state :=
  Proofs.Languages.Starlark.Functions.RecursiveActivation.rejects_before_binding cell linked denied

theorem exec_iff_run (program : Program) (config : Config) (code : Body) (state : State)
    (out : Outcome Lists.Iteration.Flow) :
    Exec program (seed program.size config) state code out ↔ run program config code state = out :=
  exec_iff_denoteBody program (seed program.size config) state code out

end Silmaril.Languages.Starlark.Functions.RecursiveActivation
