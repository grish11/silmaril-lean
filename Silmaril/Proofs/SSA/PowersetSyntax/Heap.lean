module

public import Silmaril.SSA.PowersetSyntax.HeapDefs

/-! # The heap contracts and a read that separates two entailment regimes -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

open _root_.SSA Heaps AssertionPowerset.HeapTheory

variable (B : Data)

theorem read_owned (A : Sequents (lang B)) :
    Normal A (contracts B) (readJump B) (params B) (names B) (owned B)
      (fun _ => .top) := by
  apply Typing.normalize
  apply Closure.exists_
  refine Closure.conseq (V := (Form.cell (.var (.next .here)) (.var .here)).star .emp)
    (Q := fun _ => .top) ?_ ?_ (fun _ => .refl _)
  · refine .head ⟨.var .here, .emp, rfl, ?_⟩
    refine .conseq (V := Form.top) (Q := fun _ => .top) ?_ ?_ (fun _ => .refl _)
    · exact .head ⟨fun _ => .top, .head rfl, rfl⟩
    · exact Entails.top _
  · exact Entails.unit' _

variable [DecidableEq B.Loc]

theorem pre_denote (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f))
    (e : Carrier B (contracts B f).ghost) :
    denote B (contractEnv B f u e) (contracts B f).pre =
      (B.spec.contract f u).pre (ghostEquiv B f u e) := by
  cases f with
  | read | alloc => rfl
  | write =>
    simp only [contracts, owns, project, Expr.pure, Expr.up, Expr.sub, Form.ex, denote,
      eval, Interp.interpP, Interp.var]
    exact Set.iUnion_singleton_eq_range (AssertionPowerset.Heap.cell u.1)
  | free => exact Set.iUnion_singleton_eq_range (AssertionPowerset.Heap.cell u)

theorem post_denote (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f))
    (e : Carrier B (contracts B f).ghost) (x : B.spec.impl.ty (B.sig.etrg f)) :
    denote B (Env.cons B x (contractEnv B f u e)) (contracts B f).post =
      (B.spec.contract f u).post (ghostEquiv B f u e) x := by
  cases f with
  | read | alloc | free => rfl
  | write =>
    simp only [contracts, project, Expr.pure, denote, eval, Interp.interpP, Interp.var]
    rfl

theorem zero_denote {Δ : List (lang B).Kind} (γ : Env B Δ) :
    denote B γ (Form.exZero _ _) = ∅ := by
  change (⋃ _ : PEmpty, {AssertionPowerset.Heap.empty}) = ∅
  simp

theorem padded_input : input B (padded B) = input B (owned B) := by
  funext γ x
  unfold input padded
  rw [Form.join, denote, zero_denote, Set.empty_union]

theorem read_correct :
    B.spec.Correct (readJump B) (input B (padded B)) (fun _ _ => Set.univ) := by
  rw [padded_input]
  rintro ⟨⟨⟩, l⟩ ⟨⟩
  simp only [readJump, AssertionPowerset.Spec.run, AssertionPowerset.Spec.eval, Interp.interpL,
    Interp.interpP, Interp.var]
  change AssertionPowerset.Triple (⋃ v, {AssertionPowerset.Heap.cell l v})
    (AssertionPowerset.seq (AssertionPowerset.Heap.read l) AssertionPowerset.ret)
    (fun _ => Set.univ)
  apply (AssertionPowerset.triple_iUnion _).mpr
  intro v
  refine AssertionPowerset.triple_seq (AssertionPowerset.Heap.op_valid (.read l v)) ?_
  intro y
  exact AssertionPowerset.triple_mono (AssertionPowerset.triple_ret (fun _ => Set.univ) y)
    (Set.subset_univ _) (fun _ => Set.Subset.rfl)

end Silmaril.SSA.PowersetSyntax.Proofs
