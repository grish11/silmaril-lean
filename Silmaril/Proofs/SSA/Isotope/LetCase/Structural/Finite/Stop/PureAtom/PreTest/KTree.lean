module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpen

/-! # Proofs: tests keyed by symbolic atoms

**Insertion and pruning** (derivable, no runs):
- `key_insert`: any term is a case on `test(e)` with itself in both branches;
- `test_prune`: below `test(e)`, every test keyed by the same `e` resolves to
  the branch. The test call is abstracted into the variable bound to it
  (`absK`, backwards let beta on the pure `test(e)`), the variable is
  case-split (`Sum.case_known`), and the resolved tests are reduced by case and
  let beta (`absK_known`);
- `split_equivK`: insertion followed by pruning.

**Semantics**: a test answers from the code of its key (`trun_testK`); pruning
by a key is exact wherever the model answers `b` at the key's code
(`trun_prune`, at **every** valuation); a tree whose keys avoid a code is
indifferent to the answer there (`trun_update`).

**Readback** (`kread`): at an atomic context, at the canonical input codes,
distinct symbolic keys have distinct codes (`free_eval_injective`), so a key
can be answered either way without affecting the others; both trees are split
on a key and compared branchwise; two leaves are read back by `PreProd`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Derivation Equiv HasType Pure Refinement Tm)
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
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Symbolic atoms are pure -/

theorem proj_pureT {n : Nat} {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Σ' n}
    (ht : Pure TEff.pure t) : Pure TEff.pure (projTerm p t) := by
  induction p generalizing t with
  | here => exact ht
  | fst p ih => exact ih (.let₂ ht .bv)
  | snd p ih => exact ih (.let₂ ht .bv)

/-- A symbolic value, generator applications included, is pure at
`TEff.pure`. -/
theorem free_pureT {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Σ' false Γ A) :
    Pure TEff.pure (v.term : Tm Empty Σ' n) := by
  induction v with
  | var => exact .bv
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | app f hf prod a p x ih =>
    rcases f with g | ⟨k, q⟩
    · exact proj_pureT p (.op rfl ih)
    · cases hf

section Syntax

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

theorem keyTest_typed (e : Free Σ' false Γ (.base a₀)) :
    HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') e.term) Bit :=
  .op (f := (TSig.test : Σ')) e.derivation.toHasType

theorem keyTest_pure (e : Free Σ' false Γ (.base a₀)) :
    Pure TEff.pure (Tm.op (ν := Empty) (TSig.test : Σ') e.term) :=
  .op rfl (free_pureT e)

/-- **Key insertion**: a term is a case on `test(e)` with itself in both
branches, derivably. -/
theorem key_insert (e : Free Σ' false Γ (.base a₀)) {M : Tm Empty Σ' n}
    (hM : HasType Σ' Γ₀ Γ M A) :
    Equiv TEff.pure Γ₀ Γ M (.case (.op TSig.test e.term) M.lift M.lift) A := by
  have hs := keyTest_typed e
  have hps := keyTest_pure e
  have hl : HasType Σ' Γ₀ (Γ.snoc .unit) M.lift A := hM.lift
  have bc := Equiv.bindCase (pureEff := TEff.pure) hs hl hl
  have hF : HasType Σ' Γ₀ (Γ.snoc Bit) M.lift A := hM.lift
  have sp := Stop.Pure.PureProofs.equiv_of_allTrue (pe := TEff.pure) (split_slot hF)
  rw [spec_lift, spec_lift] at sp
  have beta := Equiv.letBeta hps hs hF
  rw [PreFinProofs.lift_instantiate] at beta
  exact beta.symm.trans ((Equiv.let₁ (.refl hs) sp).trans bc.symm)

theorem lift_bsubst_up {m k : Nat} (X : Tm Empty Σ' m) (σ : Fin m → Tm Empty Σ' k) :
    X.lift.bsubst (Tm.upSub σ) = (X.bsubst σ).lift := by
  rw [Tm.lift, Tm.bsubst_rename, Tm.lift, Tm.rename_bsubst]
  rfl

open Classical in
/-- The term of a tree with every test call keyed by `e` replaced by the
newest variable. -/
noncomputable def absK (e : Free Σ' false Γ (.base a₀)) : KT Γ A → Tm Empty Σ' (n + 1)
  | .leaf (t := t) _ => t.lift
  | .test e' L R =>
    if e' = e then .case (.bv 0) (absK e L).lift (absK e R).lift
    else .case (.op TSig.test e'.term.lift) (absK e L).lift (absK e R).lift

theorem absK_inst (e : Free Σ' false Γ (.base a₀)) :
    ∀ T : KT Γ A, (absK e T).instantiate (.op TSig.test e.term) = T.term
  | .leaf _ => PreFinProofs.lift_instantiate _ _
  | .test e' L R => by
    have ihL := absK_inst e L
    have ihR := absK_inst e R
    rw [Tm.instantiate] at ihL ihR
    by_cases h : e' = e
    · subst h
      simp only [absK, ite_true]
      change Tm.case (.op TSig.test e'.term) (((absK e' L).lift).bsubst (Tm.upSub _))
        (((absK e' R).lift).bsubst (Tm.upSub _)) = _
      rw [lift_bsubst_up, lift_bsubst_up, ihL, ihR]
      rfl
    · simp only [absK, h, ite_false]
      change Tm.case (.op TSig.test (e'.term.lift.instantiate _))
        (((absK e L).lift).bsubst (Tm.upSub _)) (((absK e R).lift).bsubst (Tm.upSub _)) = _
      rw [lift_bsubst_up, lift_bsubst_up, ihL, ihR, PreFinProofs.lift_instantiate]
      rfl

theorem absK_typed (e : Free Σ' false Γ (.base a₀)) :
    ∀ T : KT Γ A, HasType Σ' Γ₀ (Γ.snoc Bit) (absK e T) A
  | .leaf d => d.toHasType.lift
  | .test e' L R => by
    by_cases h : e' = e
    · simp only [absK, h, ite_true]
      exact .case (A := .unit) (B := .unit) .bv (absK_typed e L).lift (absK_typed e R).lift
    · simp only [absK, h, ite_false]
      exact .case (.op (f := (TSig.test : Σ')) e'.derivation.toHasType.lift)
        (absK_typed e L).lift (absK_typed e R).lift

/-- **Resolving the abstracted tests at a known answer** is pruning, derivably. -/
theorem absK_known (e : Free Σ' false Γ (.base a₀)) (b : Bool) : ∀ (T : KT Γ A) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (τ : Fin n → Tm Empty Σ' m), (∀ i, HasType Σ' Γ₀ Δ (τ i) (Γ.get i)) →
    ∀ {V : Tm Empty Σ' m}, HasType Σ' Γ₀ Δ V .unit → Pure TEff.pure V →
    Equiv TEff.pure Γ₀ Δ ((absK e T).bsubst (Fin.cases (injB b V) τ))
      ((T.prune e b).term.bsubst τ) A
  | .leaf d, _, _, τ, hτ, _, _, _ => by
    change Equiv _ _ _ ((Tm.lift _).bsubst _) _ _
    rw [Tm.lift, Tm.bsubst_rename]
    exact .refl (d.toHasType.bsubst hτ)
  | .test e' L R, m, Δ, τ, hτ, V, hV, hVp => by
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Fin.cases (injB b V) τ j) ((Γ.snoc Bit).get j) := fun j => by
      cases j using Fin.cases with
      | zero => cases b
                · exact .inr hV
                · exact .inl hV
      | succ i => exact hτ i
    have hL' := ((absK_typed e L).bsubst hθ).lift (B := .unit)
    have hR' := ((absK_typed e R).bsubst hθ).lift (B := .unit)
    by_cases h : e' = e
    · subst h
      simp only [absK, ite_true]
      change Equiv _ _ _ (Tm.case (injB b V) (((absK e' L).lift).bsubst (Tm.upSub _))
        (((absK e' R).lift).bsubst (Tm.upSub _))) _ _
      rw [lift_bsubst_up, lift_bsubst_up]
      cases b with
      | true =>
        have hp : (KTree.test e' L R).prune e' true = L.prune e' true := by simp [KTree.prune]
        rw [hp]
        have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hV hL' hR'
        have e2 := Equiv.letBeta hVp hV hL'
        rw [PreFinProofs.lift_instantiate] at e2
        exact e1.trans (e2.trans (absK_known e' true L τ hτ hV hVp))
      | false =>
        have hp : (KTree.test e' L R).prune e' false = R.prune e' false := by simp [KTree.prune]
        rw [hp]
        have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hV hL' hR'
        have e2 := Equiv.letBeta hVp hV hR'
        rw [PreFinProofs.lift_instantiate] at e2
        exact e1.trans (e2.trans (absK_known e' false R τ hτ hV hVp))
    · simp only [absK, h, ite_false]
      have hp : (KTree.test e' L R).prune e b = .test e' (L.prune e b) (R.prune e b) := by
        simp [KTree.prune, h]
      rw [hp]
      change Equiv _ _ _ (Tm.case (.op TSig.test ((e'.term.lift).bsubst _))
        (((absK e L).lift).bsubst (Tm.upSub _)) (((absK e R).lift).bsubst (Tm.upSub _)))
        (Tm.case (.op TSig.test (e'.term.bsubst τ))
          (((L.prune e b).term.lift).bsubst (Tm.upSub τ))
          (((R.prune e b).term.lift).bsubst (Tm.upSub τ))) _
      rw [lift_bsubst_up, lift_bsubst_up, lift_bsubst_up, lift_bsubst_up, Tm.lift, Tm.bsubst_rename]
      have ht : HasType Σ' Γ₀ Δ (.op (TSig.test : Σ') (e'.term.bsubst τ)) Bit :=
        .op (f := (TSig.test : Σ')) (e'.derivation.toHasType.bsubst hτ)
      exact Equiv.case (.refl ht)
        ((absK_known e b L τ hτ hV hVp).rename (BoundCtx.Renaming.succ Δ .unit))
        ((absK_known e b R τ hτ hV hVp).rename (BoundCtx.Renaming.succ Δ .unit))

theorem bsubst_skip {m : Nat} (X : Tm Empty Σ' m) :
    X.bsubst (fun i => .bv i.succ.succ) = (X.lift).underBinder := by
  rw [Tm.underBinder, Tm.lift, Tm.rename_comp, ← Tm.bsubst_bv_eq_rename]
  rfl

/-- **Pruning a repeated key**: below `test(e)`, every test keyed by the same
`e` resolves to the branch, derivably. -/
theorem test_pruneK (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ (KTree.test e L R).term
      (KTree.test e (L.prune e true) (R.prune e false)).term A := by
  have hs := keyTest_typed e
  have hps := keyTest_pure e
  have hT0 := absK_typed e (KTree.test e L R)
  have shape : absK e (KTree.test e L R) = .case (.bv 0) (absK e L).lift (absK e R).lift := by
    simp [absK]
  have beta := Equiv.letBeta hps hs hT0
  rw [absK_inst] at beta
  rw [shape] at beta
  have hM : HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (absK e L).lift A := (absK_typed e L).lift
  have hN : HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (absK e R).lift A := (absK_typed e R).lift
  have known := Sum.case_known (pe := TEff.pure) hM hN
  have eL : ((absK e L).lift).bsubst knownInl =
      (absK e L).bsubst (Fin.cases (injB true (.bv 0)) (fun i => .bv i.succ.succ)) := by
    rw [Tm.lift, Tm.bsubst_rename]
    apply Tm.bsubst_congr
    intro j
    cases j using Fin.cases <;> rfl
  have eR : ((absK e R).lift).bsubst knownInr =
      (absK e R).bsubst (Fin.cases (injB false (.bv 0)) (fun i => .bv i.succ.succ)) := by
    rw [Tm.lift, Tm.bsubst_rename]
    apply Tm.bsubst_congr
    intro j
    cases j using Fin.cases <;> rfl
  rw [eL, eR] at known
  have hτ : ∀ i, HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit)
      ((fun i => .bv i.succ.succ : Fin n → Tm Empty Σ' (n + 2)) i) (Γ.get i) := fun i => .bv
  have kL := absK_known e true L _ hτ (V := .bv 0) .bv .bv
  have kR := absK_known e false R _ hτ (V := .bv 0) .bv .bv
  rw [bsubst_skip] at kL kR
  have hl := (L.prune e true).termDer.toHasType.lift (B := .unit)
  have hr := (R.prune e false).termDer.toHasType.lift (B := .unit)
  have bc := Equiv.bindCase (pureEff := TEff.pure) hs hl hr
  exact beta.symm.trans ((Equiv.let₁ (.refl hs) (known.trans
    (Equiv.case (.refl .bv) kL kR))).trans bc.symm)

/-- **Splitting on a key**: insert `test(e)` and prune both branches. -/
theorem split_equivK (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ T.term (KTree.test e (T.prune e true) (T.prune e false)).term A :=
  (key_insert e T.termDer.toHasType).trans (test_pruneK e T T)

end Syntax

/-! ## Bookkeeping -/

section Book

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

/-- The keys of a tree avoid a code. -/
def CodeAvoid (ρ : BoundEnv (CVal α Σ') Γ) (c : Code Σ') : KT Γ A → Prop
  | .leaf _ => True
  | .test e' L R => e'.eval ρ ≠ c ∧ CodeAvoid ρ c L ∧ CodeAvoid ρ c R

theorem prune_avoid (e : Free Σ' false Γ (.base a₀)) (b : Bool) :
    ∀ T : KT Γ A, (T.prune e b).Avoid e
  | .leaf _ => trivial
  | .test e' L R => by
    by_cases h : e' = e
    · subst h
      cases b
      · simpa [KTree.prune] using prune_avoid e' false R
      · simpa [KTree.prune] using prune_avoid e' true L
    · simp only [KTree.prune, h, ite_false]
      exact ⟨h, prune_avoid e b L, prune_avoid e b R⟩

theorem prune_tleaves (e : Free Σ' false Γ (.base a₀)) (b : Bool) :
    ∀ T : KT Γ A, T.TLeaves → (T.prune e b).TLeaves
  | .leaf _, h => h
  | .test e' L R, h => by
    by_cases he : e' = e
    · subst he
      cases b
      · simpa [KTree.prune] using prune_tleaves e' false R h.2
      · simpa [KTree.prune] using prune_tleaves e' true L h.1
    · simp only [KTree.prune, he, ite_false]
      exact ⟨prune_tleaves e b L h.1, prune_tleaves e b R h.2⟩

theorem size_pruneK (e : Free Σ' false Γ (.base a₀)) (b : Bool) :
    ∀ T : KT Γ A, (T.prune e b).size ≤ T.size
  | .leaf _ => le_rfl
  | .test e' L R => by
    have hL := size_pruneK e b L
    have hR := size_pruneK e b R
    by_cases he : e' = e
    · subst he
      cases b <;> simp [KTree.prune, KTree.size] <;> omega
    · simp only [KTree.prune, he, ite_false, KTree.size]
      omega

theorem size_prune_root (e : Free Σ' false Γ (.base a₀)) (b : Bool) (L R : KT Γ A) :
    ((KTree.test e L R).prune e b).size < (KTree.test e L R).size := by
  have hL := size_pruneK e b L
  have hR := size_pruneK e b R
  cases b <;> simp [KTree.prune, KTree.size] <;> omega

theorem size_posK : ∀ T : KT Γ A, 1 ≤ T.size
  | .leaf _ => le_rfl
  | .test _ L R => by simp only [KTree.size]; omega

/-- At a separated valuation, avoiding a key syntactically avoids its code. -/
theorem codeAvoid_of_avoid {ρ : BoundEnv (CVal α Σ') Γ} (sep : MixedProofs.CSeparated ρ) {N : Nat}
    (bnd : MixedProofs.CBounded ρ N) (e : Free Σ' false Γ (.base a₀)) :
    ∀ T : KT Γ A, T.Avoid e → CodeAvoid ρ (e.eval ρ) T
  | .leaf _, _ => trivial
  | .test _ L R, h => ⟨fun hc => h.1 (MixedProofs.eval_injective_of sep bnd hc),
      codeAvoid_of_avoid sep bnd e L h.2.1, codeAvoid_of_avoid sep bnd e R h.2.2⟩

end Book

variable [∀ k, Preorder (P k)]

theorem trun_free (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (v : Free Σ' false Γ A) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ v.derivation ρ = pure (v.eval ρ) := by
  rw [trun_eq_ocrun δ _ (free_tfree v), PreProdProofs.ocrun_free]

/-! ## Semantics -/

section Semantics

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

/-- **A keyed test answers from the code of its key.** -/
theorem trun_testK (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (KTree.test e L R).termDer ρ =
      if δ (e.eval ρ) then trun δ L.termDer ρ else trun δ R.termDer ρ := by
  have hc := trun_free δ e ρ
  change trun δ (.case (.op (f := (TSig.test : Σ')) e.derivation)
    (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))) ρ = _
  rw [← trun_lift δ L.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit),
    ← trun_lift δ R.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit)]
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval TSig.test (e.eval ρ) >>= _ = _
  rw [tag_eval_test]
  cases δ (e.eval ρ)
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- **Repeated keys share their answer**: wherever the model answers `b` at
the key's code, pruning the key to `b` does not change the runs, at every
valuation. -/
theorem trun_prune (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (b : Bool)
    (ρ : BoundEnv (CVal α Σ') Γ) (hb : δ (e.eval ρ) = b) :
    ∀ T : KT Γ A, trun δ (T.prune e b).termDer ρ = trun δ T.termDer ρ
  | .leaf _ => rfl
  | .test e' L R => by
    by_cases h : e' = e
    · subst h
      rw [trun_testK, hb]
      cases b with
      | true =>
        have hp : (KTree.test e' L R).prune e' true = L.prune e' true := by simp [KTree.prune]
        rw [hp, trun_prune δ e' true ρ hb L]
        rfl
      | false =>
        have hp : (KTree.test e' L R).prune e' false = R.prune e' false := by simp [KTree.prune]
        rw [hp, trun_prune δ e' false ρ hb R]
        rfl
    · have hp : (KTree.test e' L R).prune e b = .test e' (L.prune e b) (R.prune e b) := by
        simp [KTree.prune, h]
      rw [hp, trun_testK, trun_testK, trun_prune δ e b ρ hb L, trun_prune δ e b ρ hb R]

open Classical in
/-- A tree whose keys avoid a code is indifferent to the answer there. -/
theorem trun_update (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ) (c : Code Σ') (b : Bool) :
    ∀ T : KT Γ A, T.TLeaves → CodeAvoid ρ c T →
      trun (fun x => if x = c then b else δ x) T.termDer ρ = trun δ T.termDer ρ
  | .leaf d, hT, _ => by
    change trun _ d ρ = trun δ d ρ
    rw [trun_eq_ocrun _ d hT, trun_eq_ocrun δ d hT]
  | .test e' L R, hT, hc => by
    rw [trun_testK, trun_testK, trun_update δ ρ c b L hT.1 hc.2.1,
      trun_update δ ρ c b R hT.2 hc.2.2, ite_eq_right hc.1]

end Semantics

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## Readback -/

open Classical in
/-- **Readback of keyed test trees** at the canonical input codes. -/
theorem kread {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) :
    ∀ (N : Nat) (T U : KT Γ A), T.size + U.size ≤ N → T.TLeaves → U.TLeaves →
      (∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) →
      Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
  intro N
  induction N with
  | zero =>
    intro T U hs
    have := size_posK T
    have := size_posK U
    omega
  | succ N ih =>
    intro T U hs hT hU h
    let ρ := codeEnv (Φ := Σ') hΓ
    have sep := MixedProofs.codeEnv_separated (Φ := Σ') hΓ
    have bnd := MixedProofs.codeEnv_bounded (Φ := Σ') hΓ
    have split : ∀ e : Free Σ' false Γ (.base a₀),
        (∀ b, (T.prune e b).size + (U.prune e b).size ≤ N) →
        Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := fun e hsz => by
      have branch : ∀ b, Refinement TEff.pure Γ₀ Qd Γ (T.prune e b).term (U.prune e b).term A :=
        fun b => ih _ _ (hsz b) (prune_tleaves e b T hT) (prune_tleaves e b U hU) (fun δ => by
          let c := e.eval ρ
          let δ' : Code Σ' → Bool := fun x => if x = c then b else δ x
          have hb : δ' (e.eval ρ) = b := ite_eq_left rfl
          have aT := codeAvoid_of_avoid sep bnd e _ (prune_avoid e b T)
          have aU := codeAvoid_of_avoid sep bnd e _ (prune_avoid e b U)
          rw [← trun_update δ ρ c b _ (prune_tleaves e b T hT) aT,
            ← trun_update δ ρ c b _ (prune_tleaves e b U hU) aU]
          change Tagged.outcomes (trun δ' _ ρ) ⊆ Tagged.outcomes (trun δ' _ ρ)
          rw [trun_prune δ' e b ρ hb T, trun_prune δ' e b ρ hb U]
          exact h δ')
      have hsT := split_equivK e T
      have hsU := split_equivK e U
      exact (Refinement.equiv hsT).trans ((Refinement.case (Refinement.refl (keyTest_typed e))
        (PreProdProofs.refine_rename_at test_renameStable (branch true)
          (BoundCtx.Renaming.succ Γ .unit))
        (PreProdProofs.refine_rename_at test_renameStable (branch false)
          (BoundCtx.Renaming.succ Γ .unit))).trans (Refinement.equiv hsU.symm))
    cases T with
    | test e L R =>
      exact split e (fun b => by
        have := size_prune_root e b L R
        have := size_pruneK e b U
        omega)
    | leaf d =>
      cases U with
      | test e L R =>
        exact split e (fun b => by
          have := size_prune_root e b L R
          have : ((KTree.leaf d : KT Γ A).prune e b).size = 1 := rfl
          have : (KTree.leaf d : KT Γ A).size = 1 := rfl
          omega)
      | leaf d' =>
        have hi := h (fun _ => false)
        change Tagged.outcomes (trun _ d ρ) ⊆ Tagged.outcomes (trun _ d' ρ) at hi
        rw [trun_eq_ocrun _ d hT, trun_eq_ocrun _ d' hU] at hi
        exact refine_mono_test (refine_sep hΓ d d' ρ sep n bnd hi)

theorem ktree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : KT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  kread hΓ _ T U le_rfl hT hU h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
