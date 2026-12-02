module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortSumCase

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

theorem LifetimeAlive.interp {E : Edges Γ} {L : LocalLifetimes Γ} {κ : LftTerm Γ}
    (alive : LifetimeAlive E L κ) (env : Env GF Γ) :
    LocalLifetimeAlive (GF := GF) (E.interp env) (L.interp env) (env.resolveLft κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.lifetime_alive_interp alive env

theorem SumCaseSite.interp_code (site : SumCaseSite Γ) (env : Env GF Γ) :
    site.code.interp env = .case (.read .na1 (site.path.interp env))
      (site.arms.map fun arm => closeCaptures env site.bindings arm.2) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.sum_case_code site env

/-- Open [F-case-bor](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12)
for the unique and shared forms of frozen
[`type_sum.v:57–132`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L57-132).
The scrutinee is extracted at its exact source path and type. The tag
selects the arm and its payload type from the same list. -/
theorem case_borrowed (site : SumCaseSite Γ) (kind : CaseBorrow) (κ : LftTerm Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T frame : Resources Γ}
    (extract : T.Perm (site.whole kind κ :: frame)) (alive : LifetimeAlive E L κ)
    (arms : site.BorrowedArmsValid kind κ E L C frame GF) :
    (BodyJudgment.mk E L C T site.code).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.case_borrowed site kind κ extract alive arms

/-- Shared case with copy extraction, as in frozen
[`type_case_shr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L134-142).
Each arm receives its selected shared payload and keeps the original
shared sum entry at its original position in the frame. -/
theorem case_shared_keep (site : SumCaseSite Γ) (κ : LftTerm Γ)
    {E : Edges Γ} {L : LocalLifetimes Γ} {C : Continuations Γ} {T : Resources Γ}
    (member : site.whole .shared κ ∈ T) (alive : LifetimeAlive E L κ)
    (arms : ∀ arm (member : arm ∈ site.arms),
      (BodyJudgment.mk E L C (site.payload .shared κ arm.1 :: T) (site.armCode arm member)).Valid GF) :
    (BodyJudgment.mk E L C T site.code).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.case_shared_keep site κ member alive arms

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
