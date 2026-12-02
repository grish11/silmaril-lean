module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortRecursiveTraits
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n : Nat}

/-- Agreement of the ordinary type expression used by the trait checker
with the parametric body at the actual self binder. -/
theorem openRecursiveBody_interp (body : ParametricRecursiveBody (LftTerm Γ) n) (parameters : Types Γ n)
    (env : Env GF Γ) (self : TypeMeaning GF) :
    ((openRecursiveBody parameters body).interp (env.extend (s := .type) self)).ty =
      (recursiveBodyAt body parameters (env.extend (s := .type) self)).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.interp_open_recursive_body body parameters env self

theorem TraitContext.withSelf_satisfied {ambient : TraitContext Γ} {selfTraits : List Trait}
    {env : Env GF Γ} {self : TypeMeaning GF}
    (available : ambient.Satisfied env) (selfAvailable : ∀ trait ∈ selfTraits, trait.holds self.ty) :
    (ambient.withSelf selfTraits).Satisfied (env.extend (s := .type) self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.trait_context_with_self available selfAvailable

theorem RecursiveBodyHasTrait.sound {ambient : TraitContext Γ} {selfTraits : List Trait} {trait : Trait}
    {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n}
    (checked : RecursiveBodyHasTrait ambient selfTraits trait body parameters)
    (env : Env GF Γ) (self : TypeMeaning GF) (available : ambient.Satisfied env)
    (selfAvailable : ∀ t ∈ selfTraits, t.holds self.ty) :
    trait.holds (recursiveBodyAt body parameters (env.extend (s := .type) self)).ty :=
  openRecursiveBody_interp body parameters env self ▸
    HasTrait.sound checked (env.extend (s := .type) self) (TraitContext.withSelf_satisfied available selfAvailable)

private theorem oneSelf {ty : PackedType GF} {trait : Trait} (h : trait.holds ty) :
    ∀ t ∈ [trait], t.holds ty :=
  fun _ mem => (List.mem_singleton.mp mem).symm ▸ h

private theorem sendSyncSelf {ty : PackedType GF} (send : Send ty) (sync : Sync ty) :
    ∀ t : Trait, t ∈ [Trait.send, .sync] → t.holds ty := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact send
  · exact oneSelf (trait := .sync) sync t rest

variable {ambient : TraitContext Γ} {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n}

/-- Frozen [fixpoint_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L49-66). -/
theorem Ty.recursiveOpen_copy (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.copy] .copy body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    PackedCopy ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  fixpoint_copy _ (recursiveBodyAt_contractive body guard parameters env)
    (fun self copy => checked.sound env (.withoutRequirements self) available (oneSelf (trait := .copy) copy))

/-- Frozen [fixpoint_send](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L68-78)
when the open Send derivation uses only self Send. -/
theorem Ty.recursiveOpen_send (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.send] .send body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Send ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  fixpoint_send _ (recursiveBodyAt_contractive body guard parameters env)
    (fun self send => checked.sound env (.withoutRequirements self) available (oneSelf (trait := .send) send))

/-- Frozen [fixpoint_sync](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L80-90). -/
theorem Ty.recursiveOpen_sync (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.sync] .sync body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Sync ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  fixpoint_sync _ (recursiveBodyAt_contractive body guard parameters env)
    (fun self sync => checked.sound env (.withoutRequirements self) available (oneSelf (trait := .sync) sync))

/-- The shared-reference Send case may use self Sync. Justify it at
every approximant by the independently checked Sync step. -/
theorem Ty.recursiveOpen_send_sync (guard : body.Guarded)
    (sendBody : RecursiveBodyHasTrait ambient [.send, .sync] .send body parameters)
    (syncBody : RecursiveBodyHasTrait ambient [.sync] .sync body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Send ((Ty.recursiveOpen body guard parameters).interp env).ty ∧
      Sync ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  fixpoint_send_sync _ (recursiveBodyAt_contractive body guard parameters env)
    (fun self send sync => sendBody.sound env (.withoutRequirements self) available (sendSyncSelf send sync))
    (fun self sync => syncBody.sound env (.withoutRequirements self) available (oneSelf (trait := .sync) sync))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
