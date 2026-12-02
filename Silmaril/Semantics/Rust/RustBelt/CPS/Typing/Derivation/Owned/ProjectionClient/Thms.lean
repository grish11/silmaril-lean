module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProjectionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationProjectionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

open Iris.ProgramLogic

/-- A closed call returns the unique view of the product field at offset
one. The caller reads it, ends its lifetime, and frees the recovered
two-cell product and the separate caller allocation. -/
theorem projected_call_derived : MainDerivation "return" projectedCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient.projected_call_derived

theorem projected_call_adequate :
    adequate .NotStuck (entry (mainValue projected_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate projected_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
