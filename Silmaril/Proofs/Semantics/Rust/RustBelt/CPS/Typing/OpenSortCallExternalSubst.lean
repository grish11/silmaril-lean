module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
set_option backward.isDefEq.respectTransparency false

variable {Γ Δ : List VarSort} {m n : Nat}

private theorem edges_replace_append (first rest : Edges Γ) (σ : Substitution Γ Δ) :
    (first ++ rest).replace σ = first.replace σ ++ rest.replace σ := List.map_append

theorem external_sat_subst {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (σ : Substitution Γ Δ) :
    ExternalSat (E.replace σ) (L.replace σ) (target.replace σ) := by
  induction derivation with
  | nil => exact .nil
  | cons edge _ tail => exact .cons (edge.subst σ) tail

private theorem borrow_subst (κ : LftTerm Γ) (inside : CallRequirements Γ) (σ : Substitution Γ Δ) :
    (CallRequirements.borrowed κ inside).subst σ =
      CallRequirements.borrowed (κ.replace σ) (inside.subst σ) := by
  simp only [CallRequirements.borrowed, CallRequirements.subst, Edges.replace,
    List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]

private theorem append_subst (first rest : CallRequirements Γ) (σ : Substitution Γ Δ) :
    (first.append rest).subst σ = (first.subst σ).append (rest.subst σ) := by
  simp only [CallRequirements.append, CallRequirements.subst, edges_replace_append, List.map_append]

private abbrev TyRequirementsSubst (ty : Ty Γ) (σ : Substitution Γ Δ) : Prop :=
  ∀ {required}, ty.callRequirements = some required →
    (ty.subst σ).callRequirements = some (required.subst σ)

private abbrev TypesRequirementsSubst (tys : Types Γ n) (σ : Substitution Γ Δ) : Prop :=
  ∀ {required}, tys.callRequirements = some required →
    (tys.subst σ).callRequirements = some (required.subst σ)

private theorem borrow_requirements_subst (κ : LftTerm Γ) (ty : Ty Γ) (σ : Substitution Γ Δ)
    (ih : TyRequirementsSubst ty σ) {required : CallRequirements Γ}
    (reified : ty.callRequirements.map (CallRequirements.borrowed κ) = some required) :
    (ty.subst σ).callRequirements.map (CallRequirements.borrowed (κ.replace σ)) =
      some (required.subst σ) := by
  cases part : ty.callRequirements with
  | none => simp [part] at reified
  | some inside =>
    simp only [part, Option.map_some, Option.some.injEq] at reified
    subst required
    rw [ih part, Option.map_some, borrow_subst]

private theorem cons_requirements_subst (ty : Ty Γ) (rest : Types Γ n) (σ : Substitution Γ Δ)
    (ihFirst : TyRequirementsSubst ty σ) (ihRest : TypesRequirementsSubst rest σ) :
    TypesRequirementsSubst (.cons ty rest) σ := by
  intro required reified
  cases first : ty.callRequirements <;> cases tail : rest.callRequirements <;>
    simp [Types.callRequirements, first, tail] at reified
  subst required
  simp [Types.subst, Types.callRequirements, ihFirst first, ihRest tail, append_subst]

theorem ty_call_requirements_subst (ty : Ty Γ) (σ : Substitution Γ Δ)
    {required : CallRequirements Γ} (reified : ty.callRequirements = some required) :
    (ty.subst σ).callRequirements = some (required.subst σ) := by
  refine Ty.rec (motive_1 := fun _ ty => ∀ σ : Substitution _ Δ, TyRequirementsSubst ty σ)
    (motive_2 := fun _ _ types => ∀ σ : Substitution _ Δ, TypesRequirementsSubst types σ)
    ?var ?bool ?int ?uninit ?owned ?box ?unique ?shared ?product ?sum ?fn ?mu ?muOpen ?nil ?cons ty σ reified
  case var | mu | muOpen => intros; unfold TyRequirementsSubst; intro _ h; cases h
  case bool | int | uninit | fn => intros; unfold TyRequirementsSubst; intro _ h; cases h; rfl
  case nil => intros; unfold TypesRequirementsSubst; intro _ h; cases h; rfl
  case owned => intro _ _ _ ih σ _ h; exact ih σ h
  case box => intro _ _ ih σ _ h; exact ih σ h
  case unique | shared =>
    intro _ κ ty ih σ _ h
    exact borrow_requirements_subst κ ty σ (ih σ) h
  case product | sum => intro _ _ _ ih σ _ h; exact ih σ h
  case cons => intro _ _ ty rest ihFirst ihRest σ; exact cons_requirements_subst ty rest σ (ihFirst σ) (ihRest σ)

private theorem types_call_requirements_subst (tys : Types Γ n) (σ : Substitution Γ Δ)
    {required : CallRequirements Γ} (reified : tys.callRequirements = some required) :
    (tys.subst σ).callRequirements = some (required.subst σ) :=
  ty_call_requirements_subst (.product tys) σ reified

private theorem weaken_atom_subst (κ : LftTerm Γ) (σ : Substitution Γ Δ) :
    (κ.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (κ.replace σ).replace Substitution.weakenLft := by
  cases κ <;> rfl

private theorem weaken_edges_subst (E : Edges Γ) (σ : Substitution Γ Δ) :
    (E.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (E.replace σ).replace Substitution.weakenLft := by
  simp only [Edges.replace, List.map_map, Function.comp_def, weaken_atom_subst]

private theorem weaken_locals_subst (L : LocalLifetimes Γ) (σ : Substitution Γ Δ) :
    (L.replace Substitution.weakenLft).replace (σ.lift .lft) =
      (L.replace σ).replace Substitution.weakenLft := by
  simp only [LocalLifetimes.replace, List.map_map, Function.comp_def, weaken_atom_subst]

private theorem fresh_call_edges_subst (lent : List (LftTerm Γ)) (σ : Substitution Γ Δ) :
    (freshCallEdges lent).replace (σ.lift .lft) = freshCallEdges (lent.map (Atom.replace σ)) := by
  simp only [Edges.replace, freshCallEdges, List.map_map, Function.comp_def, weaken_atom_subst]
  rfl

private theorem call_edges_subst (required : CallRequirements Γ) (σ : Substitution Γ Δ) :
    required.callEdges.replace (σ.lift .lft) = (required.subst σ).callEdges := by
  simp only [CallRequirements.callEdges, CallRequirements.subst, edges_replace_append,
    weaken_edges_subst, fresh_call_edges_subst]

private theorem binder_external_subst (sig : CallSignature Γ m n) (σ : Substitution Γ Δ)
    {target : Edges (.lft :: lfts Γ m)} (reified : sig.binderExternal = some target) :
    (sig.subst σ).binderExternal = some (target.replace (Substitution.lift (σ.liftLfts m) .lft)) := by
  cases args : sig.args.callRequirements <;> cases result : sig.result.callRequirements <;>
    simp [CallSignature.binderExternal, args, result] at reified
  subst target
  simp [CallSignature.subst, CallSignature.binderExternal,
    types_call_requirements_subst _ (σ.liftLfts m) args,
    ty_call_requirements_subst _ (σ.liftLfts m) result, edges_replace_append, call_edges_subst]

private theorem select_renamed (κ : LftTerm (lfts Γ m)) (selected : Vector (LftTerm Γ) (m + 1)) :
    (κ.rename (fun a => .there a)).replace (Substitution.selectLfts selected) =
      κ.replace (Substitution.selectLfts selected.tail) := by
  cases κ <;> rfl

private theorem select_subst (σ : Substitution Γ Δ) (selected : Vector (LftTerm Γ) m)
    (i : Var (lfts Γ m) .lft) :
    ((σ.liftLfts m) i : LftTerm (lfts Δ m)).replace
        (Substitution.selectLfts (selected.map (Atom.replace σ))) =
      ((Substitution.selectLfts selected i : LftTerm Γ)).replace σ := by
  induction m with
  | zero =>
    cases image : (σ i : LftTerm Δ) <;>
      simp only [Substitution.liftLfts, Substitution.selectLfts, Term.var, Atom.replace, image]
  | succ m ih =>
    cases i with
    | here =>
      change (selected.map (Atom.replace σ)).head = selected.head.replace σ
      exact Vector.getElem_map _ (by omega)
    | there i =>
      have tail : (selected.map (Atom.replace (s := .lft) σ)).tail = selected.tail.map (Atom.replace σ) := by
        apply Vector.ext
        intro j hj
        simp only [Vector.tail_eq_cast_extract, Vector.getElem_map, Vector.getElem_cast, Vector.getElem_extract]
      change (Atom.rename (fun a => .there a) ((σ.liftLfts m) i : LftTerm (lfts Δ m))).replace
        (Substitution.selectLfts (selected.map (Atom.replace σ))) = _
      rw [select_renamed, tail]
      exact ih selected.tail i

private theorem select_fresh_subst (σ : Substitution Γ Δ) (selected : Vector (LftTerm Γ) m)
    (atom : LftTerm (.lft :: lfts Γ m)) :
    (atom.replace (Substitution.lift (σ.liftLfts m) .lft)).replace
        (Substitution.lift (Substitution.selectLfts (selected.map (Atom.replace σ))) .lft) =
      (atom.replace (Substitution.lift (Substitution.selectLfts selected) .lft)).replace (σ.lift .lft) := by
  cases atom with
  | literal => rfl
  | var i =>
    cases i with
    | here => rfl
    | there i =>
      let select : Substitution (lfts Δ m) Δ :=
        Substitution.selectLfts (selected.map (Atom.replace σ))
      have step := congrArg (Atom.replace Substitution.weakenLft) (select_subst σ selected i)
      have same : (Atom.rename (fun a => .there a) (((σ.liftLfts m) i) : LftTerm (lfts Δ m))).replace
          (select.lift .lft) =
        ((((σ.liftLfts m) i) : LftTerm (lfts Δ m)).replace select).replace Substitution.weakenLft :=
        weaken_atom_subst _ select
      exact same.trans (step.trans (weaken_atom_subst _ σ).symm)

theorem external_syntax_subst (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    (σ : Substitution Γ Δ) {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target) :
    (sig.subst σ).externalSyntax (selected.map (Atom.replace σ)) =
      some (target.replace (σ.lift .lft)) := by
  cases raw : sig.binderExternal <;> simp [CallSignature.externalSyntax, raw] at reified
  subst target
  simp only [CallSignature.externalSyntax, binder_external_subst sig σ raw, Option.map_some]
  congr 1
  simp only [Edges.replace, List.map_map, Function.comp_def, select_fresh_subst]

theorem external_certificate_subst {sig : CallSignature Γ m n} {selected : Vector (LftTerm Γ) m}
    {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (σ : Substitution Γ Δ) :
    (sig.subst σ).ExternalCertificate (selected.map (Atom.replace σ)) (E.replace σ) (L.replace σ)
      (lent.map (Atom.replace σ)) := by
  obtain ⟨target, reified, checked⟩ := certificate
  refine ⟨_, external_syntax_subst sig selected σ reified, ?_⟩
  simpa only [edges_replace_append, fresh_call_edges_subst, weaken_edges_subst, weaken_locals_subst] using
    external_sat_subst checked (σ.lift .lft)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
