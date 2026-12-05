module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Reflect
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: the ordered code model in the ordered strong Elgot class

- `const_coherent`: the Kleisli model of `ocodeModel` is typing coherent;
- `const_pureInstr`: each constant denotes `J.map` of a function, i.e. a
  central pure map;
- `const_sound`: every axiom `op (prim k p) t ⊑ op (prim k q) t` holds, by
  inclusion of downsets;
- `ocrun_le_of_valid`: ordered strong Elgot validity includes runs at every
  environment.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstProofs

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreConst (CSig ocodeModel ocrun constTheory)

set_option backward.isDefEq.respectTransparency false

variable {C : Type} {α : Type} {cty : C → α} {K : Type} {P : K → Type} {src trg : K → Ty α}
  [∀ k, Preorder (P k)]

local notation "Σ'" => CSig C cty K P src trg
local notation "OM" => ocodeModel (C := C) (cty := cty) (K := K) (P := P) (src := src) (trg := trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (CSig C cty K P src trg)))
local notation "MT" => ofTypeModel (CVal α (CSig C cty K P src trg))

theorem const_coherent :
    letI := ofInstructionModel (CVal α Σ') OM
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') OM

/-- **Constants are central pure maps**: each denotes `J.map` of a function. -/
theorem const_pureInstr :
    letI := ofInstructionModel (CVal α Σ') OM
    ∀ f : Σ', IsPure false f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
      InstructionModel.denote (J := JT) (M := MT) f = (JT).map p := by
  let _ := ofInstructionModel (CVal α Σ') OM
  intro f hf
  cases f with
  | prim k q => exact (prim_not_pure k q hf).elim
  | const c =>
    refine ⟨TypeCat.ofHom (fun x => show Code Σ' from Code.app (.const c) (encode x)), ?_⟩
    apply Kleisli.hom_ext
    apply ConcreteCategory.coe_ext
    funext x
    rfl

/-- **The ordered code model satisfies every primitive axiom.** -/
theorem const_sound :
    letI := ofInstructionModel (CVal α Σ') OM
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory constTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') OM
  intro m γ x y B ⟨a, b, ⟨k, p, q, t, hpq, ha, hb⟩, hx, hy⟩ dx dy
  subst ha hb hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (.prim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [const_coherent dx (.op dt), const_coherent dy (.op (f := (.prim k q : Σ')) dt)]
    exact traceLaws.comp_mono le_rfl (fun z => oeval_mono hpq z)

omit [∀ k, Preorder (P k)] in
private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (CVal α Σ') (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem arrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') OM
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      ocrun d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') OM (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, ocrun]
  congr 1
  funext x
  exact x.elim

/-- Ordered strong Elgot validity includes ordered code-model runs at every
environment. -/
theorem ocrun_le_of_valid {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity false (Ordered.embedTheory (constTheory (C := C) (cty := cty)
      (K := K) (P := P) (src := src) (trg := trg)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ) := by
  classical
  let _ := ofInstructionModel (CVal α Σ') OM
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws const_coherent
    (fun _ _ => ⟨rfl, rfl⟩) const_pureInstr const_sound
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective β ρ
  have hin := hle (PUnit.unit, packed)
  rw [arrow_apply d packed, arrow_apply e packed, hpacked] at hin
  exact hin

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstProofs
