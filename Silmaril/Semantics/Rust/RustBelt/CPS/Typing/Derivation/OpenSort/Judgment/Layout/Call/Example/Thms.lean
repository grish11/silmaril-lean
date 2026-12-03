module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutCallExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample

open Iris Iris.BI Packed
open Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The generated call-to-parent edge follows from lending the child
and using the caller's child-to-parent external edge. -/
theorem external_certificate : signature.ExternalCertificate selection external locals [lifetime] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.external_certificate

theorem program_valid : program.Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.program_valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  program_valid.instantiate (atWidth env n)

theorem field_offsets (env : Env GF Ambient) :
    fieldOffset (atWidth env 2) = 2 ∧ fieldOffset (atWidth env 5) = 5 :=
  ⟨rfl, rfl⟩

/-- The actual return box is followed by the residual caller context,
including the unrelated owner blocked at the caller's lifetime. -/
theorem continuation_post (env : Env GF Scope) (result : Value) :
    (receiver.interp env).inputs #v[result] =
      .hasty result.toExpr (Typing.packedBox intPacked) :: callFrame.interp env := by
  change .hasty result.toExpr (Shared.OwnedPointer.packedBox intPacked).own ::
    (callFrame.subst Substitution.weakenVal).interp (env.extend (s := .val) result) = _
  rw [LayoutResources.interp_subst, Substitution.environment_weakenVal, Shared.OwnedPointer.packedBox_own]
  rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample
