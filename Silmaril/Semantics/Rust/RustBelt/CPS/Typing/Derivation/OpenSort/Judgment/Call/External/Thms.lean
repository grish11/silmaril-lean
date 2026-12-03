module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCallExternal
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCallExternalSubst

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem ExternalSat.interp {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (env : Env GF Γ) :
    ExternalCtxSat (GF := GF) (E.interp env) (L.interp env) (target.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_sat_interp derivation env

theorem ExternalSat.subst {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (σ : Substitution Γ Δ) :
    ExternalSat (E.replace σ) (L.replace σ) (target.replace σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_sat_subst derivation σ

theorem Ty.callRequirements_interp (ty : Ty Γ) (env : Env GF Γ) {required : CallRequirements Γ}
    (reified : ty.callRequirements = some required) :
    required.interp env = (ty.interp env).requirements :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.ty_call_requirements_interp ty env reified

/-- The entire ordered `FP_wf` context, including the declaration and
generated argument and result edges, at the actual fresh call lifetime. -/
theorem CallSignature.externalSyntax_interp (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target)
    (env : Env GF Γ) (fresh : Lft) :
    target.interp (env.extend (s := .lft) fresh) =
      (sig.interp env (selected.map env.resolveLft)).external fresh :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_syntax_interp sig selected reified env fresh

theorem CallSignature.externalSyntax_subst (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    (σ : Substitution Γ Δ) {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target) :
    (sig.subst σ).externalSyntax (selected.map (Atom.replace σ)) =
      some (target.replace (σ.lift .lft)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_syntax_subst sig selected σ reified

/-- Soundness against the frozen [`type_call'` premise](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L324-342).
The fresh-to-lent edges are supplied by lifetime allocation and lending
in the call rule. Caller local lifetimes are interpreted at the ambient valuation. -/
theorem CallSignature.ExternalCertificate.interp {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (env : Env GF Γ) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
      (L.interp env) ((sig.interp env (selected.map env.resolveLft)).external fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_certificate_interp certificate env fresh

theorem CallSignature.ExternalCertificate.subst {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (σ : Substitution Γ Δ) :
    (sig.subst σ).ExternalCertificate (selected.map (Atom.replace σ)) (E.replace σ) (L.replace σ)
      (lent.map (Atom.replace σ)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_certificate_subst certificate σ

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
