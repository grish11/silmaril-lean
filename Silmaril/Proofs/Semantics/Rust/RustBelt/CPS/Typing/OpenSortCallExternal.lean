module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Lifetime Packed
set_option backward.isDefEq.respectTransparency false

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem external_sat_interp {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (env : Env GF Γ) :
    ExternalCtxSat (GF := GF) (E.interp env) (L.interp env) (target.interp env) := by
  induction derivation with
  | nil => exact elctx_sat_nil _ _
  | cons head _ tail => exact elctx_sat_lft_incl _ _ _ (head.interp env) tail

private theorem borrow_interp (κ : LftTerm Γ) (inside : CallRequirements Γ) (env : Env GF Γ) :
    (CallRequirements.borrowed κ inside).interp env =
      ⟨[env.resolveLft κ], inside.external.interp env ++
        (inside.lifetimes.map env.resolveLft).map (env.resolveLft κ, ·)⟩ := by
  simp only [CallRequirements.interp, CallRequirements.borrowed, Edges.interp, List.map_append,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil, Env.resolveLft]

private abbrev TyRequirementsInterp (ty : Ty Γ) (env : Env GF Γ) : Prop :=
  ∀ {required}, ty.callRequirements = some required → required.interp env = (ty.interp env).requirements

private abbrev TypesRequirementsInterp (types : Types Γ n) (env : Env GF Γ) : Prop :=
  ∀ {required}, types.callRequirements = some required →
    required.interp env = aggregateRequirements (types.interp env).toList

private theorem borrow_requirements_interp (κ : LftTerm Γ) (ty : Ty Γ) (env : Env GF Γ)
    (ih : TyRequirementsInterp ty env) {required : CallRequirements Γ}
    (reified : ty.callRequirements.map (CallRequirements.borrowed κ) = some required) :
    required.interp env = RecursiveBody.Requirements.mk [env.resolveLft κ]
      ((ty.interp env).requirements.external ++
        (ty.interp env).requirements.lifetimes.map (env.resolveLft κ, ·)) := by
  cases part : ty.callRequirements with
  | none => simp [part] at reified
  | some inside =>
    simp only [part, Option.map_some, Option.some.injEq] at reified
    subst required
    rw [borrow_interp, ← ih part]
    rfl

private theorem cons_requirements_interp (ty : Ty Γ) (rest : Types Γ n) (env : Env GF Γ)
    (ihFirst : TyRequirementsInterp ty env) (ihRest : TypesRequirementsInterp rest env) :
    TypesRequirementsInterp (.cons ty rest) env := by
  intro required reified
  cases first : ty.callRequirements <;> cases tail : rest.callRequirements <;>
    simp [Types.callRequirements, first, tail] at reified
  subst required
  have entries : ((Types.cons ty rest).interp env).toList =
      ty.interp env :: (rest.interp env).toList := by
    rw [Types.interp, Vector.toList_cast, Vector.toList_append]
    rfl
  rw [entries]
  change (CallRequirements.append _ _).interp env =
    ⟨(ty.interp env).requirements.lifetimes ++ (aggregateRequirements (rest.interp env).toList).lifetimes,
     (ty.interp env).requirements.external ++ (aggregateRequirements (rest.interp env).toList).external⟩
  rw [← ihFirst first, ← ihRest tail]
  simp only [CallRequirements.append, CallRequirements.interp, Edges.interp, List.map_append]

theorem ty_call_requirements_interp (ty : Ty Γ) (env : Env GF Γ) {required : CallRequirements Γ}
    (reified : ty.callRequirements = some required) :
    required.interp env = (ty.interp env).requirements := by
  refine Ty.rec (motive_1 := fun _ ty => ∀ env : Env GF _, TyRequirementsInterp ty env)
    (motive_2 := fun _ _ types => ∀ env : Env GF _, TypesRequirementsInterp types env)
    ?var ?bool ?int ?uninit ?owned ?box ?unique ?shared ?product ?sum ?fn ?mu ?muOpen ?nil ?cons ty env reified
  case var | mu | muOpen => intros; unfold TyRequirementsInterp; intro _ h; cases h
  case bool | int | uninit | fn => intros; unfold TyRequirementsInterp; intro _ h; cases h; rfl
  case nil => intros; unfold TypesRequirementsInterp; intro _ h; cases h; rfl
  case owned => intro _ _ _ ih env _ h; exact ih env h
  case box => intro _ _ ih env _ h; exact ih env h
  case unique | shared =>
    intro _ κ ty ih env _ h
    exact borrow_requirements_interp κ ty env (ih env) h
  case product | sum => intro _ _ _ ih env _ h; exact ih env h
  case cons => intro _ _ ty rest ihFirst ihRest env; exact cons_requirements_interp ty rest env (ihFirst env) (ihRest env)

private theorem types_call_requirements_interp (types : Types Γ n) (env : Env GF Γ)
    {required : CallRequirements Γ} (reified : types.callRequirements = some required) :
    required.interp env = aggregateRequirements (types.interp env).toList :=
  ty_call_requirements_interp (.product types) env reified

theorem fresh_call_edges_interp (lent : List (LftTerm Γ)) (env : Env GF Γ) (fresh : Lft) :
    (freshCallEdges lent).interp (env.extend (s := .lft) fresh) =
      (lent.map env.resolveLft).map (fresh, ·) := by
  simp only [freshCallEdges, Edges.interp, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro κ _
  cases κ <;> rfl

private theorem edges_interp_append (first rest : Edges Γ) (env : Env GF Γ) :
    (first ++ rest).interp env = first.interp env ++ rest.interp env := List.map_append

theorem call_external_interp (E : Edges Γ) (lent : List (LftTerm Γ)) (env : Env GF Γ) (fresh : Lft) :
    (freshCallEdges lent ++ E.replace Substitution.weakenLft).interp (env.extend (s := .lft) fresh) =
      callExternal (E.interp env) (lent.map env.resolveLft) fresh := by
  rw [edges_interp_append, fresh_call_edges_interp, Edges.interp_subst, Substitution.environment_weakenLft]
  rfl

private theorem call_edges_interp (requirements : CallRequirements Γ) (env : Env GF Γ) (fresh : Lft) :
    requirements.callEdges.interp (env.extend (s := .lft) fresh) =
      (requirements.interp env).external ++ (requirements.interp env).lifetimes.map (fresh, ·) := by
  simp only [CallRequirements.callEdges, CallRequirements.interp, edges_interp_append,
    fresh_call_edges_interp, Edges.interp_subst, Substitution.environment_weakenLft]

theorem external_syntax_interp (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target)
    (env : Env GF Γ) (fresh : Lft) :
    target.interp (env.extend (s := .lft) fresh) =
      (sig.interp env (selected.map env.resolveLft)).external fresh := by
  cases args : sig.args.callRequirements <;> cases result : sig.result.callRequirements <;>
    simp [CallSignature.externalSyntax, CallSignature.binderExternal, args, result] at reified
  subst target
  rw [Edges.interp_subst, Substitution.environment_lift (b := .lft), Substitution.environment_selectLfts]
  simp only [edges_interp_append, call_edges_interp, CallSignature.interp, functionParams, List.append_assoc]
  rw [types_call_requirements_interp sig.args (env.extendLfts (selected.map env.resolveLft)) args,
    ty_call_requirements_interp sig.result (env.extendLfts (selected.map env.resolveLft)) result]

theorem external_certificate_interp {sig : CallSignature Γ m n} {selected : Vector (LftTerm Γ) m}
    {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (env : Env GF Γ) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
      (L.interp env) ((sig.interp env (selected.map env.resolveLft)).external fresh) := by
  obtain ⟨target, reified, checked⟩ := certificate
  have interpreted := external_sat_interp checked (env.extend (s := .lft) fresh)
  rwa [call_external_interp, LocalLifetimes.interp_subst, Substitution.environment_weakenLft,
    external_syntax_interp sig selected reified] at interpreted

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
