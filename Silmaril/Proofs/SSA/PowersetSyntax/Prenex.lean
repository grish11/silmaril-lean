module

public import Silmaril.SSA.PowersetSyntax.PrenexDefs

/-! # Expand a shared prefix and derive the example with two distinct prefixes -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

open _root_.SSA

section

variable {S : Sig} {D : Language S} {A : Sequents D} {Γ : Ctx S} {L : S.LTy}
    {H : Relation D Γ L .reg} {Δ : List D.Kind} {ρ : Names D Γ Δ}
    {U : Form D Δ} {Q : Label D Δ L}

theorem prenex_expand (h : Prenex H Δ ρ U Q) : Closure A H Δ ρ U Q := by
  induction h with
  | choices c =>
    induction c with
    | empty => exact .empty rfl
    | one a => exact .head a
    | join _ _ i j => exact .either i j
  | bind _ ih => exact .exists_ ih

private theorem ex_intro {a : D.Kind} (e : Expr D Δ a) (P : Form D (a :: Δ)) :
    Entails A (P.inst e) P.ex := by
  have h := Entails.sub (Sub.cons e Expr.var) (.exRight (A := A) (.refl P.ex))
  change Entails A (P.inst e) (P.ex.up.inst e) at h
  rwa [Form.up_inst] at h

end

open PrenexExample

variable {B : Base} {Δ Ξ : List B.lang.Kind} (σ : Sub B.lang Δ Ξ)
    (p : Predicate B [.inr .ghost])

private theorem first_sub : first.sub σ = first := by
  unfold first Expr.sub
  congr 1
  funext _ x
  nomatch x

private theorem fromParam_sub (y : Expr B.lang Δ (.inr .param)) :
    (fromParam y).sub σ = fromParam (y.sub σ) := by
  unfold fromParam
  rw [Expr.sub]
  congr 1
  funext _ x
  cases x with
  | here => rfl
  | next z => nomatch z

private theorem mark_sub (e : Expr B.lang Δ (.inr .ghost)) :
    (mark p e).sub σ = mark p (e.sub σ) := by
  unfold mark Form.sub
  congr 1
  funext _ x
  cases x with
  | here => rfl
  | next z => nomatch z

private theorem allowed_sub : (allowed p).sub σ = allowed p := by
  unfold allowed
  change ((mark p first).sub σ).join ((mark p (fromParam (.var .here))).sub σ.lift).ex = _
  rw [mark_sub, first_sub, mark_sub, fromParam_sub]
  rfl

variable (E : Existing B)

private theorem check_typed (ρ : Names B.lang [.unit] Δ) :
    Typing (bare B.lang) (contracts E) (suffix B) Δ ρ (allowed .exit) (fun _ => .top) := by
  refine .conseq (V := (allowed .exit).star .emp) (Q := fun _ => .top) ?_ ?_ (fun _ => .refl _)
  · refine .head ⟨first, .emp, ?_, ?_⟩
    · unfold Contract.input
      rw [show (contracts E (.inr .check)).pre = allowed .exit from rfl, allowed_sub]
    · refine .conseq (V := Form.top) (Q := fun _ => .top) ?_ ?_ (fun _ => .refl _)
      · exact .head ⟨fun _ => .top, .head rfl, rfl⟩
      · exact Entails.top _
  · exact Entails.unit' _

private theorem start_typed (ρ : Names B.lang [] Δ) (e : Expr B.lang Δ (.inr .ghost))
    (k : Entails (bare B.lang) (mark .exit e) (allowed .exit)) :
    Typing (bare B.lang) (contracts E) (code B) Δ ρ (mark .entry e) (fun _ => .top) := by
  refine .conseq (V := (mark .entry e).star .emp) (Q := fun _ => .top) ?_ ?_ (fun _ => .refl _)
  · refine .head ⟨e, .emp, ?_, ?_⟩
    · unfold Contract.input
      erw [show (contracts E (.inr .start)).pre = mark .entry (.var .here) from rfl, mark_sub]
      rfl
    · refine .conseq (check_typed E ρ.extend) ?_ (fun _ => .refl _)
      have h := Entails.sub (Rename.sub (Slot.next (b := (Sum.inl .unit : B.lang.Kind)))) k
      rw [mark_sub, allowed_sub] at h
      unfold Contract.output
      erw [show (contracts E (.inr .start)).post = mark .exit (.var (.next .here)) from rfl, mark_sub]
      exact (Entails.unit _).trans h
  · exact Entails.unit' _

theorem prenex_example :
    Normal (bare B.lang) (contracts E) (code B) [] (names B) (allowed .entry) (fun _ => .top) := by
  apply Typing.normalize
  apply Closure.either
  · exact start_typed E _ first (.inl _ _)
  · apply Closure.exists_
    refine start_typed E _ (fromParam (.var .here)) ?_
    have h := ex_intro (A := bare B.lang) (Δ := [.inr .param])
      (Expr.var .here) (mark .exit (fromParam (.var .here)))
    rw [Form.inst, mark_sub, fromParam_sub] at h
    exact h.trans (.inr _ _)

end Silmaril.SSA.PowersetSyntax.Proofs
