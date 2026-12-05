module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection

/-! # Proofs: opaque test-free leaves against explicit requests

An **opaque leaf** is any typed term `t` whose runs ignore the test model
(`Indiff`); test-free terms are opaque leaves.

- `abortEquiv_mono`: `PreProd`'s normalization equations at purity `false` hold
  at `TEff.pure`;
- **head exposure**: against an explicit request `let x = r_p(x_i) in …`, the
  normal form (`PHead`, from `MixedProofs.pnormalize_atomic`) of an opaque leaf is
  forced by the runs: a value head contradicts the request, and a request head
  has the same key, a label related to `p`, and an operand whose code is that
  of `x_i`, so by injectivity of symbolic values at separated codes the operand
  **is** the slot `x_i` (`operand_var`). The leaf is then derivably
  `let x = r_q(x_i) in body`, and `body` is again an opaque leaf
  (`indiff_body`, by reply cancellation);
- `readTO` / `readOT`: a tree against an opaque leaf, in either direction:
  tests of the tree are inserted into the leaf (`case_insert`), requests expose
  the leaf's head, and two leaves are read back by `PreProd`;
- `tree_read_opaque`: **independent trees with opaque test-free leaves**.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit)
  (P := TP P) (src := tsrc a₀ src) (trg := ttrg trg)
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- The runs of an opaque leaf ignore the test model. -/
@[expose] def Indiff {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) : Prop :=
  ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
    Tagged.outcomes (trun δ d ρ) = Tagged.outcomes (PreProd.ocrun d ρ)

theorem indiff_tfree {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (ht : TFree t) : Indiff d :=
  fun δ ρ => by rw [trun_eq_ocrun δ d ht]

omit [∀ k, Preorder (P k)] in
/-- Equations at purity `false` hold at `TEff.pure`. -/
theorem abortEquiv_mono {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : AbortEquiv false Γ₀ β a b A) : AbortEquiv TEff.pure Γ₀ β a b A := by
  induction h with
  | equiv h => exact .equiv (ProdCallsProofs.equiv_mono pure_incl h)
  | primitive law ha hb => exact .primitive law ha hb
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- An equation at purity `false` keeps a leaf opaque and gives refinements. -/
theorem indiff_congr {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (h : AbortEquiv false Γ₀ Γ t u A)
    (hd : Indiff d) : Indiff e := fun δ ρ => by
  rw [← trun_of_abortEquiv δ d e (abortEquiv_mono h) ρ, hd δ ρ,
    PreProdProofs.ocrun_of_abortEquiv d e h ρ]

theorem refine_of_false {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (h : AbortEquiv false Γ₀ Γ t u A) : Refinement TEff.pure Γ₀ Qd Γ t u A :=
  PreProdProofs.refine_of_abortEquiv_at seq_test (abortEquiv_mono h)

theorem ocrun_request (k : K) (q : P k) {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n)
    (hi : Γ.get i = src k) {b : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (ρ : BoundEnv (CVal α Σ') Γ) :
    PreProd.ocrun (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) db) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k q : Σ')
        (cast (congrArg (CVal α Σ') hi) (ρ i)) >>= fun y => PreProd.ocrun db (ρ.snoc y)) := by
  change ((PreProd.ocrun (varDerivation i hi) ρ >>= _) >>= _) = _
  rw [PreProdProofs.ocrun_var, pure_bind]
  rfl

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one₂ (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
private theorem of_mul_inj₂ {e e' : CEvent α Σ'} {w w' : FreeMonoid (CEvent α Σ')}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- **Reply cancellation** for any two continuations of the same request. -/
theorem bind_cancel (k : K) (p q : P k) (c : CVal α Σ' (src k)) {B : Type}
    (F G : CVal α Σ' (trg k) → CObs α Σ' B)
    (h : Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k p : Σ') c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k q : Σ') c >>= G))
    (y : CVal α Σ' (trg k)) : Tagged.outcomes (F y) ⊆ Tagged.outcomes (G y) := by
  rintro ⟨r, w⟩ hrw
  have hm := h (Tagged.mem_bind.mpr (.inr ⟨y, _, w,
    mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩, hrw, rfl⟩))
  rcases Tagged.mem_bind.mp hm with ⟨t, _, hmem⟩ | ⟨y', u, v, hy, hv, huv⟩
  · exact (of_mul_ne_one₂ _ w (oeval_error hmem).1).elim
  · obtain ⟨p', _, hp'⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hw⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      subst hw
      obtain ⟨he, rfl⟩ := of_mul_inj₂ huv
      have : y' = y := eq_of_heq (CEvent.mk.inj he).2.2
      subst this
      exact hv

/-- **The continuation of an exposed request is again an opaque leaf.** -/
theorem indiff_body (k : K) (q : P k) {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n)
    (hi : Γ.get i = src k) {b : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A)
    (h : Indiff (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) db)) :
    Indiff db := fun δ ρ' => by
  rw [env_eta ρ']
  have e := h δ (fun j => ρ' j.succ)
  rw [trun_request, ocrun_request] at e
  exact Set.Subset.antisymm
    (bind_cancel k q q _ _ _ e.le _)
    (bind_cancel k q q _ _ _ e.ge _)

omit [∀ k, Preorder (P k)] in
/-- **The operand of an exposed request is the slot**: a symbolic value with the
slot's code at a separated environment is that slot. -/
theorem operand_var {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ)
    {ρ : BoundEnv (CVal α Σ') Γ} (sep : CSeparated ρ) {N : Nat} (bnd : CBounded ρ N) {B : Ty α}
    (a : Free Σ' false Γ B) (i : Fin n) (hi : Γ.get i = B)
    (h : a.eval ρ = cast (congrArg (CVal α Σ') hi) (ρ i)) : a.term = .bv i := by
  obtain ⟨a₁, h₁⟩ := hΓ i
  have hB : B = .base a₁ := hi.symm.trans h₁
  subst hB
  have := MixedProofs.eval_injective_of (pe := false) sep bnd (A := .base a₁)
    (a₁ := a) (a₂ := Free.var i a₁ h₁) h
  rw [this]
  rfl

omit [∀ k, Preorder (P k)] in
/-- An opaque leaf at a separated environment: its normal head, with its runs. -/
theorem leaf_head {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) {t : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) :
    ∃ (u : Tm Empty Σ' n) (_ : PHead Σ' false Γ A u), AbortEquiv false Γ₀ Γ t u A :=
  MixedProofs.pnormalize_atomic PreProdProofs.gen_pureProduct hΓ d

/-- **A tree against an opaque leaf.** -/
theorem readTO : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T : SK Γ A) → T.size ≤ fuel → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) →
    CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N →
    (π : Code Σ' → Option Bool) → (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → {t : Tm Empty Σ' n} → (d : Derivation Σ' Γ₀ Γ t A) → Indiff d →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ (T.termDer true) ρ) ⊆
      Tagged.outcomes (trun δ d ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) t A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T hs; exact absurd (size_pos T) (by omega)
  | succ fuel ih =>
  intro n Γ A T hs hΓ ρ sep tsep N bnd tbnd π hπ aT t d hd h
  classical
  have δ0 := cons_extend π
  cases T with
  | leaf dt du ht hu =>
    have hi := h _ δ0
    change Tagged.outcomes (trun _ dt ρ) ⊆ _ at hi
    rw [trun_eq_ocrun _ dt ht, hd] at hi
    exact refine_mono_test (refine_sep hΓ dt d ρ sep N bnd hi)
  | test x hx L R =>
    obtain ⟨hnk, hL, hR⟩ := aT
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have eq := test_prune x hx L R true
    have branch : ∀ (b : Bool) (B : SK Γ A), B.size ≤ fuel → B.TAvoid (Known ρ π) →
        (∀ δ, δ cx = b → Cons π δ → Tagged.outcomes (trun δ ((B.pruneSlot x b).termDer true) ρ) ⊆
          Tagged.outcomes (trun δ d ρ)) →
        Refinement TEff.pure Γ₀ Qd Γ ((B.pruneSlot x b).term true) t A := by
      intro b B hB hav hrun
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      refine ih (B.pruneSlot x b) ((size_prune B x b).trans hB) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_mono _ (fun i hk => ?_) (avoid_prune B x b hav)) d hd
        (fun δ hc => hrun δ (cons_x δ hc) (cons_back δ hc))
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · obtain ⟨hi, hs'⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs'⟩
    have runs : ∀ δ, trun δ ((Skel.test x hx L R).termDer true) ρ =
        trun δ ((Skel.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).termDer true) ρ :=
      fun δ => trun_of_abortEquiv δ _ _ (.equiv eq) ρ
    have hsz : (Skel.test x hx L R).size = L.size + R.size + 1 := rfl
    have refL := branch true L (by omega) hL (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, trun_test] at hh
      simpa [cx, hb] using hh)
    have refR := branch false R (by omega) hR (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, trun_test] at hh
      simpa [cx, hb] using hh)
    exact (Refinement.equiv eq).trans
      ((Refinement.case (Refinement.refl (test_typed hx))
        (PreProdProofs.refine_rename_at test_renameStable refL (BoundCtx.Renaming.succ Γ .unit))
        (PreProdProofs.refine_rename_at test_renameStable refR (BoundCtx.Renaming.succ Γ .unit))).trans
        (Refinement.equiv (case_insert x hx d.toHasType).symm))
  | req k p q i hi a ha Tn =>
    obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
    have hdu := indiff_congr d ph.typing hu hd
    have runs : ∀ δ, Tagged.outcomes (trun δ d ρ) = Tagged.outcomes (trun δ ph.typing ρ) :=
      fun δ => by rw [trun_of_abortEquiv δ d ph.typing (abortEquiv_mono hu) ρ]
    have tagT : (Except.error ⟨(TSig.eprim k p : Σ'), cast (congrArg (CVal α Σ') hi) (ρ i)⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (PreProd.ocrun ph.typing ρ) := by
      rw [← hdu (fun c => (π c).getD false) ρ, ← runs]
      apply h _ δ0
      change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ'))
        (varDerivation i hi)) (Tn.termDer true)) ρ)
      rw [trun_request, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases ph with
    | ret v =>
      exfalso
      rw [PHead.typing, PreProdProofs.ocrun_free] at tagT
      cases (mem_pure.mp tagT).1
    | @request _ _ _ f hf arg body typed next heads replay =>
      change _ ∈ Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed) ρ) at tagT
      rw [PreProdProofs.request_ocrun, Tagged.mem_bind] at tagT
      cases f with
      | gen g => exact absurd rfl hf
      | prim key qf =>
      rcases tagT with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc⟩ := oeval_error hmem
        obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc)
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
        subst hk
        obtain rfl := eq_of_heq hpp
        have hcode : arg.eval ρ = cast (congrArg (CVal α Σ') hi) (ρ i) := (eq_of_heq harg).symm
        have hterm := operand_var hΓ sep bnd arg i hi hcode
        -- The leaf is derivably `let x = r_qf(x_i) in body`.
        have d' : Derivation Σ' Γ₀ Γ (.let₁ (.op (TSig.eprim k qf : Σ') (.bv i)) body) A :=
          .let₁ (.op (f := (TSig.eprim k qf : Σ')) (varDerivation i hi)) typed
        have hueq : (Tm.let₁ (.op (TSig.eprim k qf : Σ') arg.term) body) =
            .let₁ (.op (TSig.eprim k qf) (.bv i)) body := by rw [hterm]
        have hu' : AbortEquiv false Γ₀ Γ t (.let₁ (.op (TSig.eprim k qf : Σ') (.bv i)) body) A :=
          hueq ▸ hu
        have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) (varDerivation i hi)) typed) :=
          indiff_congr d _ hu' hd
        have incl : ∀ δ, Cons π δ → Tagged.outcomes (trun δ ((Skel.req k p q i hi a ha Tn).termDer true) ρ) ⊆
            Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) (varDerivation i hi))
              typed) ρ) := fun δ hc => by
          rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu') ρ]
          exact h δ hc
        obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd ha
        have ihn := ih Tn (by change Tn.size + 1 ≤ fuel + 1 at hs; omega) (atomic_snoc' hΓ ha)
          (ρ.snoc (freshReply ha N)) sep' (tsep_snoc tsep tbnd ha) (N + 1) bnd' (tbnd_snoc tbnd ha) π
          (fun c b e => by
            obtain ⟨m, hm, em⟩ := hπ c b e
            exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
          (avoid_snoc ha hπ Tn aT) typed (indiff_body k qf i hi typed hd')
          (fun δ hc => trun_cancel δ k p qf i hi (Tn.termDer true) typed ρ (incl δ hc) _)
        have hv : HasType Σ' Γ₀ Γ (.bv i) (src k) := hi ▸ .bv
        have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
        have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k qf : Σ')) hv
        exact (Refinement.let₁ (Refinement.refl hp) ihn).trans
          ((Refinement.let₁ (.primitive (Or.inl ⟨k, p, qf, .bv i, hp'', rfl, rfl⟩) hp hq)
            (Refinement.refl typed.toHasType)).trans
            (refine_of_false (AbortEquiv.symm hu')))
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one₂ e' vv)

/-- **An opaque leaf against a tree.** -/
theorem readOT : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T : SK Γ A) → T.size ≤ fuel → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) →
    CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N →
    (π : Code Σ' → Option Bool) → (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → {t : Tm Empty Σ' n} → (d : Derivation Σ' Γ₀ Γ t A) → Indiff d →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ d ρ) ⊆
      Tagged.outcomes (trun δ (T.termDer true) ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ t (T.term true) A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T hs; exact absurd (size_pos T) (by omega)
  | succ fuel ih =>
  intro n Γ A T hs hΓ ρ sep tsep N bnd tbnd π hπ aT t d hd h
  classical
  have δ0 := cons_extend π
  cases T with
  | leaf dt du ht hu =>
    have hi := h _ δ0
    change _ ⊆ Tagged.outcomes (trun _ dt ρ) at hi
    rw [trun_eq_ocrun _ dt ht, hd] at hi
    exact refine_mono_test (refine_sep hΓ d dt ρ sep N bnd hi)
  | test x hx L R =>
    obtain ⟨hnk, hL, hR⟩ := aT
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have eq := test_prune x hx L R true
    have branch : ∀ (b : Bool) (B : SK Γ A), B.size ≤ fuel → B.TAvoid (Known ρ π) →
        (∀ δ, δ cx = b → Cons π δ → Tagged.outcomes (trun δ d ρ) ⊆
          Tagged.outcomes (trun δ ((B.pruneSlot x b).termDer true) ρ)) →
        Refinement TEff.pure Γ₀ Qd Γ t ((B.pruneSlot x b).term true) A := by
      intro b B hB hav hrun
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      refine ih (B.pruneSlot x b) ((size_prune B x b).trans hB) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_mono _ (fun i hk => ?_) (avoid_prune B x b hav)) d hd
        (fun δ hc => hrun δ (cons_x δ hc) (cons_back δ hc))
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · obtain ⟨hi, hs'⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs'⟩
    have runs : ∀ δ, trun δ ((Skel.test x hx L R).termDer true) ρ =
        trun δ ((Skel.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).termDer true) ρ :=
      fun δ => trun_of_abortEquiv δ _ _ (.equiv eq) ρ
    have hsz : (Skel.test x hx L R).size = L.size + R.size + 1 := rfl
    have refL := branch true L (by omega) hL (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, trun_test] at hh
      simpa [cx, hb] using hh)
    have refR := branch false R (by omega) hR (fun δ hb hc => by
      have hh := h δ hc
      rw [runs, trun_test] at hh
      simpa [cx, hb] using hh)
    exact (Refinement.equiv (case_insert x hx d.toHasType)).trans
      ((Refinement.case (Refinement.refl (test_typed hx))
        (PreProdProofs.refine_rename_at test_renameStable refL (BoundCtx.Renaming.succ Γ .unit))
        (PreProdProofs.refine_rename_at test_renameStable refR (BoundCtx.Renaming.succ Γ .unit))).trans
        (Refinement.equiv eq.symm))
  | req k p q i hi a ha Tn =>
    obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
    have hdu := indiff_congr d ph.typing hu hd
    have eT : ∀ δ, trun δ ((Skel.req k p q i hi a ha Tn : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_request δ k p i hi (Tn.termDer true) ρ
    have hle : Tagged.outcomes (PreProd.ocrun ph.typing ρ) ⊆
        Tagged.outcomes (trun (fun c => (π c).getD false)
          ((Skel.req k p q i hi a ha Tn : SK Γ A).termDer true) ρ) := by
      rw [← hdu (fun c => (π c).getD false) ρ,
        ← trun_of_abortEquiv _ d ph.typing (abortEquiv_mono hu) ρ]
      exact h _ δ0
    rw [eT] at hle
    cases ph with
    | ret v =>
      exfalso
      have hm := hle (by rw [PHead.typing, PreProdProofs.ocrun_free]; exact mem_pure.mpr ⟨rfl, rfl⟩)
      rcases Tagged.mem_bind.mp hm with ⟨tc, htc, _⟩ | ⟨y, uu, vv, hy, _, huv⟩
      · cases htc
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact of_mul_ne_one₂ e' vv huv
    | @request _ _ _ f hf arg body typed next heads replay =>
      cases f with
      | gen g => exact absurd rfl hf
      | prim key qf =>
      have own : (Except.error ⟨(PrSig.prim key qf : Σ'), arg.eval ρ⟩,
          (1 : FreeMonoid (CEvent α Σ'))) ∈
          Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed) ρ) := by
        rw [PreProdProofs.request_ocrun, Tagged.mem_bind]
        exact .inl ⟨_, rfl, mem_oeval.mpr ⟨qf, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
      rcases Tagged.mem_bind.mp (hle own) with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc⟩ := oeval_error hmem
        obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc)
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
        subst hk
        obtain rfl := eq_of_heq hpp
        have hcode : arg.eval ρ = cast (congrArg (CVal α Σ') hi) (ρ i) := eq_of_heq harg
        have hterm := operand_var hΓ sep bnd arg i hi hcode
        have hueq : (Tm.let₁ (.op (TSig.eprim k qf : Σ') arg.term) body) =
            .let₁ (.op (TSig.eprim k qf) (.bv i)) body := by rw [hterm]
        have hu' : AbortEquiv false Γ₀ Γ t (.let₁ (.op (TSig.eprim k qf : Σ') (.bv i)) body) A :=
          hueq ▸ hu
        have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) (varDerivation i hi)) typed) :=
          indiff_congr d _ hu' hd
        have incl : ∀ δ, Cons π δ → Tagged.outcomes (trun δ
            (.let₁ (.op (f := (TSig.eprim k qf : Σ')) (varDerivation i hi)) typed) ρ) ⊆
            Tagged.outcomes (trun δ ((Skel.req k p q i hi a ha Tn).termDer true) ρ) :=
          fun δ hc => by
            rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu') ρ]
            exact h δ hc
        obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd ha
        have ihn := ih Tn (by change Tn.size + 1 ≤ fuel + 1 at hs; omega) (atomic_snoc' hΓ ha)
          (ρ.snoc (freshReply ha N)) sep' (tsep_snoc tsep tbnd ha) (N + 1) bnd' (tbnd_snoc tbnd ha) π
          (fun c b e => by
            obtain ⟨m, hm, em⟩ := hπ c b e
            exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
          (avoid_snoc ha hπ Tn aT) typed (indiff_body k qf i hi typed hd')
          (fun δ hc => trun_cancel δ k qf p i hi typed (Tn.termDer true) ρ (incl δ hc) _)
        have hv : HasType Σ' Γ₀ Γ (.bv i) (src k) := hi ▸ .bv
        have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k qf : Σ')) hv
        have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
        exact (refine_of_false hu').trans
          ((Refinement.let₁ (Refinement.refl hq) ihn).trans
            (Refinement.let₁ (.primitive (Or.inl ⟨k, qf, p, .bv i, hp'', rfl, rfl⟩) hq hp)
              (Refinement.refl (Tn.termDer true).toHasType)))
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one₂ e' vv)

/-- **Readback of two independent trees with opaque test-free leaves.** -/
theorem tree_read_opaque : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T U : SK Γ A) → T.size + U.size ≤ fuel → Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) →
    CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N →
    (π : Code Σ' → Option Bool) → (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → U.TAvoid (Known ρ π) →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ (T.termDer true) ρ) ⊆
      Tagged.outcomes (trun δ (U.termDer true) ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T U hs; exact absurd (size_pos T) (by omega)
  | succ fuel ih =>
  intro n Γ A T U hs hΓ ρ sep tsep N bnd tbnd π hπ aT aU h
  classical
  -- Split both trees on a slot not yet answered.
  have split : ∀ (x : Fin n) (hx : Γ.get x = .base a₀), ¬ Known ρ π x →
      (∀ b, (T.pruneSlot x b).size + (U.pruneSlot x b).size ≤ fuel) →
      Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A := by
    intro x hx hnk hsz
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have branch : ∀ b : Bool, Refinement TEff.pure Γ₀ Qd Γ ((T.pruneSlot x b).term true)
        ((U.pruneSlot x b).term true) A := by
      intro b
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      have known' : ∀ i, Known ρ π' i → Known ρ π i ∨ i = x := fun i hk => by
        obtain ⟨hi, hs'⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs'⟩
      refine ih (T.pruneSlot x b) (U.pruneSlot x b) (hsz b) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_mono _ known' (avoid_prune T x b aT)) (avoid_mono _ known' (avoid_prune U x b aU))
        (fun δ hc => ?_)
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · rw [← run_split δ x hx T ρ b (cons_x δ hc), ← run_split δ x hx U ρ b (cons_x δ hc)]
        exact h δ (cons_back δ hc)
    exact split_reassemble x hx T U (branch true) (branch false)
  have δ0 := cons_extend π
  cases T with
  | test x hx L R =>
    exact split x hx aT.1 (fun b => by
      have := size_prune_test x hx L R b
      have := size_prune U x b
      omega)
  | leaf dt du ht hu =>
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L R b
        have : ((Skel.leaf dt du ht hu : SK Γ A).pruneSlot x b).size =
          (Skel.leaf dt du ht hu : SK Γ A).size := rfl
        omega)
    | leaf et eu ht' hu' =>
      have hi := h _ δ0
      change Tagged.outcomes (trun _ dt ρ) ⊆ Tagged.outcomes (trun _ et ρ) at hi
      rw [trun_eq_ocrun _ dt ht, trun_eq_ocrun _ et ht'] at hi
      exact refine_mono_test (refine_sep hΓ dt et ρ sep N bnd hi)
    | req k' p' q' i' hi' a' ha' Un =>
      exact readOT (Skel.req k' p' q' i' hi' a' ha' Un : SK Γ A).size _ le_rfl hΓ ρ sep tsep N bnd
        tbnd π hπ aU dt (indiff_tfree dt ht) h
  | req k p q i hi a ha Tn =>
    have eT : ∀ δ, trun δ ((Skel.req k p q i hi a ha Tn : SK Γ A).termDer true) ρ = _ :=
      fun δ => trun_request δ k p i hi (Tn.termDer true) ρ
    have tag : ∀ δ, (Except.error ⟨(TSig.eprim k p : Σ'), cast (congrArg (CVal α Σ') hi) (ρ i)⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun δ ((Skel.req k p q i hi a ha Tn : SK Γ A).termDer true) ρ) := by
      intro δ
      rw [eT, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_test x hx L R b
        have : ((Skel.req k p q i hi a ha Tn : SK Γ A).pruneSlot x b).size ≤
          (Skel.req k p q i hi a ha Tn : SK Γ A).size := size_prune _ x b
        omega)
    | leaf et eu ht' hu' =>
      exact readTO (Skel.req k p q i hi a ha Tn : SK Γ A).size _ le_rfl hΓ ρ sep tsep N bnd tbnd
        π hπ aT et (indiff_tfree et ht') h
    | req k' p' q' i' hi' a' ha' Un =>
      have hm := h _ δ0 (tag _)
      have eU : trun (fun c => (π c).getD false)
          ((Skel.req k' p' q' i' hi' a' ha' Un : SK Γ A).termDer true) ρ = _ :=
        trun_request _ k' p' i' hi' (Un.termDer true) ρ
      rw [eU, Tagged.mem_bind] at hm
      rcases hm with ⟨t, ht2, hmem⟩ | ⟨y, u, v, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc⟩ := oeval_error hmem
        obtain ⟨hf, harg⟩ := CCall.mk.inj ((Except.error.inj ht2).trans hc)
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf
        obtain rfl := Sum.inl.inj hk
        obtain rfl := eq_of_heq hpp
        have hcode := eq_of_heq harg
        obtain ⟨b0, hb0⟩ := hΓ i
        have hb0' : Γ.get i' = .base b0 := hi'.trans (hi.symm.trans hb0)
        have h3 : CVal α Σ' (src k) = CVal α Σ' (.base b0) := congrArg (CVal α Σ') (hi.symm.trans hb0)
        have hcode' := congrArg (cast h3) hcode
        rw [cast_cast, cast_cast] at hcode'
        obtain rfl := tsep i i' b0 hb0 hb0' hcode'
        obtain ⟨sep', bnd'⟩ := fresh_separated sep bnd ha
        have ihn := ih Tn Un (by
            change Tn.size + 1 + (Un.size + 1) ≤ fuel + 1 at hs
            omega) (atomic_snoc' hΓ ha) (ρ.snoc (freshReply ha N)) sep' (tsep_snoc tsep tbnd ha)
          (N + 1) bnd' (tbnd_snoc tbnd ha) π
          (fun c b e => by
            obtain ⟨m, hm, em⟩ := hπ c b e
            exact ⟨m, Nat.lt_succ_of_lt hm, em⟩)
          (avoid_snoc ha hπ Tn aT) (avoid_snoc ha hπ Un aU)
          (fun δ hc => trun_cancel δ k p p' i hi (Tn.termDer true) (Un.termDer true) ρ (h δ hc) _)
        have hv : HasType Σ' Γ₀ Γ (.bv i) (src k) := hi ▸ .bv
        have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
        have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p' : Σ')) hv
        exact (Refinement.let₁ (Refinement.refl hp) ihn).trans
          (Refinement.let₁ (.primitive (Or.inl ⟨k, p, p', .bv i, hp'', rfl, rfl⟩) hp hq)
            (Refinement.refl (Un.termDer true).toHasType))
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one₂ e' v)

/-- **Readback of two independent trees with opaque test-free leaves** at the
canonical codes. -/
theorem tree_refine_opaque {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : SK Γ A)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ (U.termDer true) (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ (T.term true) (U.term true) A :=
  tree_read_opaque (T.size + U.size) T U le_rfl hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ)
    (tsep_codeEnv hΓ) n (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) (fun _ => none)
    (fun _ _ e => by cases e)
    (avoid_mono T (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_false T))
    (avoid_mono U (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_false U))
    (fun δ _ => h δ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
