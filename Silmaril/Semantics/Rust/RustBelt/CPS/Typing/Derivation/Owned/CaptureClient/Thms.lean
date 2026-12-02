module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaptureClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationCaptureClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient

open Iris.ProgramLogic

/-- Interpret the common syntax-directed prefix producing the recursive closure. -/
theorem with_recursive_capture_derived {root : Lifetime.Lft} {tail : Expr}
    (derived : Body "return" [(root, [])] ["run", "flag", "finish", "return"]
      [(.var "run", .function scheme), (.var "flag", .whole (.uninit 2)), (.var "finish", .function scheme)] tail) :
    Body "return" [(root, [])] ["return"] [] (withRecursiveCapture tail) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient.with_recursive_capture_derived derived

/-- A recursive call selects the base arm, which calls the captured function.
The caller also calls the original function slot and frees both allocations. -/
theorem capture_call_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient.capture_call_derived

theorem capture_call_adequate :
    adequate .NotStuck (entry (mainValue capture_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate capture_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient
