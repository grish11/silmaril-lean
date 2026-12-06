module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtx

/-! # Proofs: the fragment normalizer

- `norm_equiv`: for **every** derivation and assignment of symbolic values,
  the substituted term is derivably equal (`AbortEquiv` at `TEff.pure`) to the
  term of `BTree.norm d σ`. Each step is a derivable equation under the
  substitution: let beta for a bound value, pair and let beta for an unpacked
  value, case and let beta for a cased value, unit replay of the payload of a
  test (`unit_replay`), and for a request, let congruence with shape
  extensionality (`MixedProofs.shape_ext_at`) whose per-shape cases are the
  normalized continuations against the openings of the built body
  (`open_built`). No run or denotation is used;
- `norm_tleaves`: on the syntactic fragment `Frag`, every leaf is test-free.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreProd (PrSig PTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-! ## Substitution bookkeeping -/

section Subst

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

theorem evalValue_term (σ : Assignment Γ Δ) {v : Tm Empty Σ' n} {C : Ty α}
    (d : Derivation Σ' Γ₀ Γ v C) (h : isValue v = true) :
    ((evalValue σ d h).term : Tm Empty Σ' m) = v.bsubst (Assignment.terms σ) := by
  induction d with
  | bv => rfl
  | unit => rfl
  | pair da db iha ihb => exact congrArg₂ Tm.pair (iha σ _) (ihb σ _)
  | inl da ih => exact congrArg Tm.inl (ih σ _)
  | inr db ih => exact congrArg Tm.inr (ih σ _)
  | fv => cases h
  | op => cases h
  | let₁ => cases h
  | let₂ => cases h
  | case => cases h
  | abort => cases h

theorem snoc_terms (σ : Assignment Γ Δ) {A : Ty α} (v : Symbol Δ A) :
    Assignment.terms (Φ := Σ') (Assignment.snoc σ v) = Fin.cases v.term (Assignment.terms σ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem terms_typed (σ : Assignment Γ Δ) :
    ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := fun j => symbol_typed (σ j)

/-- Opening a substituted continuation at a shape is substituting the shape's
assignment. -/
theorem open_bsubst (σ : Assignment Γ Δ) {R : Ty α} (s : Shape R) (b : Tm Empty Σ' (n + 1)) :
    s.open Δ (b.bsubst (Tm.upSub (Assignment.terms σ))) =
      b.bsubst (Assignment.terms (openAssign σ s)) := by
  rw [Shape.open, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Tm.lift ((σ i).term)).bsubst _ = ((σ i).rename (s.weaken Δ)).term
    rw [Symbol.rename_term, Tm.lift, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
    rfl

theorem tfree_bsubst : ∀ {n m : Nat} (t : Tm Empty Σ' n) (θ : Fin n → Tm Empty Σ' m),
    TFree t → (∀ i, TFree (θ i)) → TFree (t.bsubst θ)
  | _, _, .fv x, _, _, _ => x.elim
  | _, _, .bv i, _, _, hθ => hθ i
  | _, _, .unit, _, _, _ => trivial
  | _, _, .op _ a, θ, h, hθ => ⟨h.1, tfree_bsubst a θ h.2 hθ⟩
  | _, _, .let₁ a b, θ, h, hθ => ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b _ h.2 (upSub_tfree hθ)⟩
  | _, _, .pair a b, θ, h, hθ => ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b θ h.2 hθ⟩
  | _, _, .let₂ a b, θ, h, hθ =>
    ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b _ h.2 (upSub_tfree (upSub_tfree hθ))⟩
  | _, _, .inl a, θ, h, hθ => tfree_bsubst a θ h hθ
  | _, _, .inr a, θ, h, hθ => tfree_bsubst a θ h hθ
  | _, _, .case e l r, θ, h, hθ => ⟨tfree_bsubst e θ h.1 hθ, tfree_bsubst l _ h.2.1 (upSub_tfree hθ),
      tfree_bsubst r _ h.2.2 (upSub_tfree hθ)⟩
  | _, _, .abort a, θ, h, hθ => tfree_bsubst a θ h hθ
where
  upSub_tfree {n m : Nat} {θ : Fin n → Tm Empty Σ' m} (hθ : ∀ i, TFree (θ i)) :
      ∀ i, TFree (Tm.upSub θ i) := fun i => by
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact tfree_rename _ _ (hθ i)

theorem symbol_tfree {A : Ty α} (v : Symbol Δ A) : TFree (v.term : Tm Empty Σ' m) := by
  induction v with
  | var => trivial
  | unit => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih

theorem normLeaf_tl {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A)
    (σ : Assignment Γ Δ) (h : TFree t) : (normLeaf d σ).TLeaves :=
  tfree_bsubst t _ h (fun i => symbol_tfree (σ i))

end Subst

/-! ## Views -/

theorem reqView_none {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ a A) (h : reqView d = none) : reqOperand a = false := by
  cases d with
  | @op _ _ f v dv =>
    rcases f with g | ⟨k | u, p⟩
    · rfl
    · by_cases hv : isValue v = true
      · exact absurd h (by simp [reqView, hv])
      · simpa [reqOperand] using hv
    · rfl
  | _ => rfl

theorem testView_none {n : Nat} {Γ : BoundCtx (Ty α) n} {e : Tm Empty Σ' n} {C : Ty α}
    (d : Derivation Σ' Γ₀ Γ e C) (h : testView d = none) : testOperand e = false := by
  cases d with
  | @op _ _ f v dv =>
    rcases f with g | ⟨k | u, p⟩
    · rfl
    · rfl
    · cases u
      change Unit at p
      cases p
      by_cases hv : isValue v = true
      · exact absurd h (by simp [testView, hv])
      · simpa [testOperand] using hv
  | _ => rfl

/-! ## Derivable equality -/

/-- **The normalizer is derivably correct**, for every derivation and
assignment. -/
theorem norm_equiv : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : Assignment Γ Δ),
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (Assignment.terms σ)) (BTree.norm d σ).term A := by
  intro n Γ t A d
  induction d with
  | fv h => intro m Δ σ; exact Refinement.refl (substDer (.fv h) _ (fun i => (σ i).derivation)).toHasType
  | bv => intro m Δ σ; exact Refinement.refl (substDer .bv _ (fun i => (σ i).derivation)).toHasType
  | op da _ =>
    intro m Δ σ; exact Refinement.refl (substDer (.op da) _ (fun i => (σ i).derivation)).toHasType
  | unit => intro m Δ σ; exact Refinement.refl .unit
  | pair da db _ _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.pair da db) _ (fun i => (σ i).derivation)).toHasType
  | inl da _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.inl (B := _) da) _ (fun i => (σ i).derivation)).toHasType
  | inr db _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.inr (A := _) db) _ (fun i => (σ i).derivation)).toHasType
  | abort da _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.abort (C := _) da) _ (fun i => (σ i).derivation)).toHasType
  | @let₁ n Γ a b A B da db _ ihb =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have hb' := db.toHasType.bsubst (upSub_typed hθ A)
    change AbortEquiv _ _ _ (Tm.let₁ (a.bsubst _) (b.bsubst (Tm.upSub _)))
      (normLet σ da (fun σ' => BTree.norm db σ') (normLeaf (.let₁ da db) σ)).term B
    unfold normLet
    by_cases h : isValue a = true
    · rw [dite_eq_left h]
      have e1 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT (evalValue σ da h))
        (symbol_typed (Φ := Σ') (evalValue σ da h)) hb'
      rw [inst_upSub] at e1
      rw [← evalValue_term σ da h]
      have ih := ihb (Assignment.snoc σ (evalValue σ da h))
      rw [snoc_terms] at ih
      exact (Refinement.equiv e1).trans ih
    · rw [dite_eq_right h]
      cases hr : reqView da with
      | none => exact Refinement.refl (substDer (.let₁ da db) _ (fun i => (σ i).derivation)).toHasType
      | some r =>
        obtain ⟨k, p, v, dv, hv, hA, ha⟩ := r
        subst hA ha
        have hop : (v.bsubst (Assignment.terms σ)) =
            (Free.ofSymbol (Φ := Σ') (pe := false) (evalValue σ dv hv)).term := by
          rw [MixedProofs.ofSymbol_term, evalValue_term]
        change AbortEquiv _ _ _ (Tm.let₁ (Tm.op (TSig.eprim k p) (v.bsubst _)) _)
          (Tm.let₁ (Tm.op (TSig.eprim k p) (Free.ofSymbol (evalValue σ dv hv)).term)
            (elimAt (trg k) (Δ.snoc (trg k)) 0 (fun s =>
              (BTree.norm db (openAssign σ s)).term.rename (BTree.contRen s).toFun))) B
        rw [hop]
        have hv' := (Free.ofSymbol (Φ := Σ') (pe := false) (evalValue σ dv hv)).derivation.toHasType
        have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv'
        refine Refinement.let₁ (Refinement.refl hp) ?_
        refine MixedProofs.shape_ext_at (trg k) hb'
          (body_hasType (fun s => BTree.norm db (openAssign σ s))) (fun s => ?_)
        rw [open_bsubst]
        exact (ihb (openAssign σ s)).trans (Refinement.equiv (open_built
          (fun s => (BTree.norm db (openAssign σ s)).term)
          (fun s => (BTree.norm db (openAssign σ s)).termDer.toHasType) s).symm)
  | @let₂ n Γ e c A B C de dc _ ihc =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    change AbortEquiv _ _ _ (Tm.let₂ (e.bsubst _) (c.bsubst (Tm.upSub (Tm.upSub _))))
      (normLet₂ σ de (fun σ' => BTree.norm dc σ') (normLeaf (.let₂ de dc) σ)).term C
    unfold normLet₂
    by_cases h : isValue e = true
    · rw [dite_eq_left h]
      have he := evalValue_term σ de h
      generalize evalValue σ de h = w at he ⊢
      cases w with
      | pair x y =>
        change AbortEquiv _ _ _ _ (BTree.norm dc (Assignment.snoc (Assignment.snoc σ x) y)).term C
        rw [← he]
        have hx := symbol_typed (Φ := Σ') x
        have hy := symbol_typed (Φ := Σ') y
        have hc' := dc.toHasType.bsubst (upSub_typed (upSub_typed hθ A) B)
        have e1 := Equiv.pairBeta (pureEff := TEff.pure) hx hy hc'
        have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT x) hx (.let₁ hy.lift hc')
        have hlift : (Tm.lift (y.term : Tm Empty Σ' m)).bsubst (Fin.cases x.term Tm.bv) = y.term := by
          rw [Tm.lift, Tm.bsubst_rename]
          exact Tm.bsubst_id _
        have hcases : ∀ j, HasType Σ' Γ₀ Δ (Fin.cases (x.term : Tm Empty Σ' m)
            (Assignment.terms σ) j) ((Γ.snoc A).get j) := fun j => by
          cases j using Fin.cases with
          | zero => exact hx
          | succ j => exact hθ j
        have hL := dc.toHasType.bsubst (upSub_typed hcases B)
        have e3 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT y) hy hL
        rw [inst_upSub] at e3
        change Equiv _ _ _ _ (Tm.let₁ ((Tm.lift (y.term : Tm Empty Σ' m)).bsubst
          (Fin.cases x.term Tm.bv)) ((c.bsubst (Tm.upSub (Tm.upSub (Assignment.terms σ)))).bsubst
            (Tm.upSub (Fin.cases x.term Tm.bv)))) _ at e2
        rw [hlift, upSub_comp_cases] at e2
        have ih := ihc (Assignment.snoc (Assignment.snoc σ x) y)
        rw [snoc_terms, snoc_terms] at ih
        exact (Refinement.equiv (e1.trans (e2.trans e3))).trans ih
    · rw [dite_eq_right h]
      exact Refinement.refl (substDer (.let₂ de dc) _ (fun i => (σ i).derivation)).toHasType
  | @case n Γ e l r A B C de dl dr _ ihl ihr =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have hl' := dl.toHasType.bsubst (upSub_typed hθ A)
    have hr' := dr.toHasType.bsubst (upSub_typed hθ B)
    change AbortEquiv _ _ _ (Tm.case (e.bsubst _) (l.bsubst (Tm.upSub _)) (r.bsubst (Tm.upSub _)))
      (normCase σ de (fun σ' => BTree.norm dl σ') (fun σ' => BTree.norm dr σ')
        (normLeaf (.case de dl dr) σ)).term C
    unfold normCase
    by_cases h : isValue e = true
    · rw [dite_eq_left h]
      have he := evalValue_term σ de h
      generalize evalValue σ de h = w at he ⊢
      cases w with
      | inl x =>
        change AbortEquiv _ _ _ _ (BTree.norm dl (Assignment.snoc σ x)).term C
        rw [← he]
        have hx := symbol_typed (Φ := Σ') x
        have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hx hl' hr'
        have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT x) hx hl'
        rw [inst_upSub] at e2
        have ih := ihl (Assignment.snoc σ x)
        rw [snoc_terms] at ih
        exact (Refinement.equiv (e1.trans e2)).trans ih
      | inr y =>
        change AbortEquiv _ _ _ _ (BTree.norm dr (Assignment.snoc σ y)).term C
        rw [← he]
        have hy := symbol_typed (Φ := Σ') y
        have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hy hl' hr'
        have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT y) hy hr'
        rw [inst_upSub] at e2
        have ih := ihr (Assignment.snoc σ y)
        rw [snoc_terms] at ih
        exact (Refinement.equiv (e1.trans e2)).trans ih
    · rw [dite_eq_right h]
      cases ht : testView de with
      | none => exact Refinement.refl (substDer (.case de dl dr) _ (fun i => (σ i).derivation)).toHasType
      | some tv =>
        obtain ⟨v, dv, hv, hC, he⟩ := tv
        dsimp only
        subst he
        cases hC
        have hve := evalValue_term σ dv hv
        generalize evalValue σ dv hv = w at hve ⊢
        cases w with
        | var j a hj =>
          change AbortEquiv _ _ _ _ (Tm.case (.op TSig.test (.bv j))
            (BTree.norm dl (Assignment.snoc σ .unit)).term.lift
            (BTree.norm dr (Assignment.snoc σ .unit)).term.lift) C
          change (Tm.bv j : Tm Empty Σ' m) = _ at hve
          change AbortEquiv _ _ _ (Tm.case (Tm.op TSig.test (v.bsubst _)) _ _) _ C
          rw [← hve]
          have side : ∀ {k : Tm Empty Σ' (n + 1)} {T : BT Δ C},
              HasType Σ' Γ₀ (Δ.snoc .unit) (k.bsubst (Tm.upSub (Assignment.terms σ))) C →
              AbortEquiv TEff.pure Γ₀ Δ (k.bsubst (Assignment.terms (Assignment.snoc σ .unit)))
                T.term C →
              AbortEquiv TEff.pure Γ₀ (Δ.snoc .unit) (k.bsubst (Tm.upSub (Assignment.terms σ)))
                T.term.lift C := by
            intro k T hk hT
            have u := MixedProofs.allTrue (pe := TEff.pure) (unit_replay hk)
            rw [inst_upSub] at u
            rw [snoc_terms] at hT
            exact u.trans (MixedProofs.abortEquiv_lift_at hT)
          have hx : HasType Σ' Γ₀ Δ (Tm.bv j) (.base a₀) := hj ▸ .bv
          exact Refinement.case (Refinement.refl (HasType.op (Φ := Σ') (Γ := Γ₀)
            (f := (TSig.test : Σ')) hx)) (side hl' (ihl _)) (side hr' (ihr _))

/-! ## Test-free leaves on the fragment -/

/-- **On the fragment, every leaf of the normal form is test-free.** -/
theorem norm_tleaves : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A), Frag t → ∀ {m : Nat} {Δ : BoundCtx (Ty α) m}
    (σ : Assignment Γ Δ), (BTree.norm d σ).TLeaves := by
  intro n Γ t A d
  induction d with
  | fv h => intro hF m Δ σ; exact normLeaf_tl (.fv h) σ hF
  | bv => intro hF m Δ σ; exact normLeaf_tl .bv σ hF
  | op da _ => intro hF m Δ σ; exact normLeaf_tl (.op da) σ hF
  | unit => intro hF m Δ σ; exact normLeaf_tl .unit σ hF
  | pair da db _ _ => intro hF m Δ σ; exact normLeaf_tl (.pair da db) σ hF
  | inl da _ => intro hF m Δ σ; exact normLeaf_tl (.inl (B := _) da) σ hF
  | inr db _ => intro hF m Δ σ; exact normLeaf_tl (.inr (A := _) db) σ hF
  | abort da _ => intro hF m Δ σ; exact normLeaf_tl (.abort (C := _) da) σ hF
  | @let₁ n Γ a b A B da db _ ihb =>
    intro hF m Δ σ
    change (normLet σ da (fun σ' => BTree.norm db σ') (normLeaf (.let₁ da db) σ)).TLeaves
    simp only [Frag] at hF
    unfold normLet
    by_cases h : isValue a = true
    · rw [dite_eq_left h]
      rw [ite_eq_left (by simp [h])] at hF
      exact ihb hF _
    · rw [dite_eq_right h]
      cases hr : reqView da with
      | none =>
        rw [ite_eq_right (by simp [h, reqView_none da hr])] at hF
        exact normLeaf_tl (.let₁ da db) σ hF
      | some r =>
        obtain ⟨k, p, v, dv, hv, hA, ha⟩ := r
        subst hA ha
        rw [ite_eq_left (by simp [reqOperand, hv])] at hF
        exact fun s => ihb hF _
  | @let₂ n Γ e c A B C de dc _ ihc =>
    intro hF m Δ σ
    change (normLet₂ σ de (fun σ' => BTree.norm dc σ') (normLeaf (.let₂ de dc) σ)).TLeaves
    simp only [Frag] at hF
    unfold normLet₂
    by_cases h : isValue e = true
    · rw [dite_eq_left h]
      rw [ite_eq_left h] at hF
      generalize evalValue σ de h = w
      cases w with
      | pair x y => exact ihc hF _
    · rw [dite_eq_right h]
      rw [ite_eq_right h] at hF
      exact normLeaf_tl (.let₂ de dc) σ hF
  | @case n Γ e l r A B C de dl dr _ ihl ihr =>
    intro hF m Δ σ
    change (normCase σ de (fun σ' => BTree.norm dl σ') (fun σ' => BTree.norm dr σ')
      (normLeaf (.case de dl dr) σ)).TLeaves
    simp only [Frag] at hF
    unfold normCase
    by_cases h : isValue e = true
    · rw [dite_eq_left h]
      rw [ite_eq_left (by simp [h])] at hF
      generalize evalValue σ de h = w
      cases w with
      | inl x => exact ihl hF.1 _
      | inr y => exact ihr hF.2 _
    · rw [dite_eq_right h]
      cases ht : testView de with
      | none =>
        rw [ite_eq_right (by simp [h, testView_none de ht])] at hF
        exact normLeaf_tl (.case de dl dr) σ hF
      | some tv =>
        obtain ⟨v, dv, hv, hC, he⟩ := tv
        dsimp only
        subst he
        rw [ite_eq_left (by simp [testOperand, hv])] at hF
        cases hC
        generalize evalValue σ dv hv = w
        cases w with
        | var j a hj =>
          change BTree.TLeaves (BTree.test j hj _ _)
          exact ⟨ihl hF.1 _, ihr hF.2 _⟩

/-! ## Test-free terms are in the fragment -/

theorem frag_of_tfree : ∀ {n : Nat} (t : Tm Empty Σ' n), TFree t → Frag t
  | _, .fv _, h => h
  | _, .bv _, h => h
  | _, .unit, h => h
  | _, .op _ _, h => h
  | _, .pair _ _, h => h
  | _, .inl _, h => h
  | _, .inr _, h => h
  | _, .abort _, h => h
  | _, .let₁ a b, h => by
    simp only [Frag]
    split
    · exact frag_of_tfree b h.2
    · exact h
  | _, .let₂ e c, h => by
    simp only [Frag]
    split
    · exact frag_of_tfree c h.2
    · exact h
  | _, .case e l r, h => by
    simp only [Frag]
    split
    · exact ⟨frag_of_tfree l h.2.1, frag_of_tfree r h.2.2⟩
    · exact h

/-! ## Identity assignments -/

theorem slotSym_term {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) :
    ∀ (X : Ty α) (h : Γ.get i = X) (hx : ∃ a, X = .base a),
      ((slotSym i X h hx).term : Tm Empty Σ' n) = .bv i
  | .base _, _, _ => rfl
  | .unit, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .empty, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .product _ _, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .coprod _ _, _, hx => by obtain ⟨_, h⟩ := hx; cases h

theorem atomAssign_term {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) (i : Fin n) :
    ((atomAssign hΓ i).term : Tm Empty Σ' n) = .bv i :=
  slotSym_term i _ rfl _

theorem terms_id {n : Nat} {Γ : BoundCtx (Ty α) n} (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (t : Tm Empty Σ' n) :
    t.bsubst (Assignment.terms σ) = t :=
  (Tm.bsubst_congr hσ t).trans (Tm.bsubst_id t)

theorem upSub_terms_id {n : Nat} {Γ : BoundCtx (Ty α) n} (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (t : Tm Empty Σ' (n + 1)) :
    t.bsubst (Tm.upSub (Assignment.terms σ)) = t := by
  refine (Tm.bsubst_congr (fun j => ?_) t).trans (Tm.bsubst_id t)
  cases j using Fin.cases with
  | zero => rfl
  | succ i => exact congrArg Tm.lift (hσ i)

/-- Under an identity assignment, the normal form of a fragment term is a tree
with test-free leaves, derivably equal to the term. -/
theorem norm_spec {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (hF : Frag t) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) :
    (BTree.norm d σ).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Γ t (BTree.norm d σ).term A := by
  have e := norm_equiv d σ
  rw [terms_id σ hσ] at e
  exact ⟨norm_tleaves d hF σ, e⟩

/-- At each shape of a composite newest slot, the normal form of the opening. -/
theorem norm_open {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} {t : Tm Empty Σ' (n + 1)}
    (d : Derivation Σ' Γ₀ (Γ.snoc X) t A) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (s : Shape X) :
    AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (BTree.norm d (openAssign σ s)).term A := by
  have e := norm_equiv d (openAssign σ s)
  rwa [← open_bsubst, upSub_terms_id σ hσ] at e

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## Composition with the iffs -/

theorem refine_iff_of_abortEquiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t t' u u' : Tm Empty Σ' n}
    {A : Ty α} (ht : AbortEquiv TEff.pure Γ₀ Γ t t' A) (hu : AbortEquiv TEff.pure Γ₀ Γ u u' A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔ Refinement TEff.pure Γ₀ Qd Γ t' u' A :=
  ⟨fun h => (PreProdProofs.refine_of_abortEquiv_at seq_test (AbortEquiv.symm ht)).trans
      (h.trans (PreProdProofs.refine_of_abortEquiv_at seq_test hu)),
    fun h => (PreProdProofs.refine_of_abortEquiv_at seq_test ht).trans
      (h.trans (PreProdProofs.refine_of_abortEquiv_at seq_test (AbortEquiv.symm hu)))⟩

/-- **Fragment terms are compared through their normal forms.** -/
theorem frag_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      Refinement TEff.pure Γ₀ Qd Γ (BTree.norm d σ).term (BTree.norm e σ).term A := by
  have et := norm_equiv d σ
  have eu := norm_equiv e σ
  rw [terms_id σ hσ] at et eu
  exact refine_iff_of_abortEquiv et eu

/-- **Readback of fragment terms at an atomic context**, with no supplied tree. -/
theorem frag_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : Frag t)
    (he : Frag u)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ e (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ t u A := by
  obtain ⟨hT, et⟩ := norm_spec d hd (atomAssign hΓ) (atomAssign_term hΓ)
  obtain ⟨hU, eu⟩ := norm_spec e he (atomAssign hΓ) (atomAssign_term hΓ)
  refine (refine_iff_of_abortEquiv et eu).mpr (btree_refine hΓ _ _ hT hU (fun δ => ?_))
  rw [← trun_of_abortEquiv δ d _ et, ← trun_of_abortEquiv δ e _ eu]
  exact h δ

/-- The plan of one composite slot whose witnesses are the normal forms of the
openings. -/
def fragSlotPlan {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    CPlan G gsrc gtrg K P src trg a₀ A (Γ.snoc X) t u :=
  slotPlan hΓ (fun s => BTree.norm d (openAssign (atomAssign hΓ) s))
    (fun s => BTree.norm e (openAssign (atomAssign hΓ) s))
    (fun _ => norm_tleaves d hd _) (fun _ => norm_tleaves e he _)
    (norm_open d (atomAssign hΓ) (atomAssign_term hΓ))
    (norm_open e (atomAssign hΓ) (atomAssign_term hΓ))

theorem frag_slot_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    Refinement TEff.pure Γ₀ Qd (Γ.snoc X) t u A ↔
      ∀ s : Shape X, Refinement TEff.pure Γ₀ Qd (s.extend Γ).2
        (BTree.norm d (openAssign (atomAssign hΓ) s)).term
        (BTree.norm e (openAssign (atomAssign hΓ) s)).term A :=
  slot_iff hΓ d e _ _ (fun _ => norm_tleaves d hd _) (fun _ => norm_tleaves e he _)
    (norm_open d (atomAssign hΓ) (atomAssign_term hΓ))
    (norm_open e (atomAssign hΓ) (atomAssign_term hΓ))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
