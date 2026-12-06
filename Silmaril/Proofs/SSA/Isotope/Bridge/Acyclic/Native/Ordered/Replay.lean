module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: native ordered replay on written structured λSSA -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetCase.LocallyNameless (Derivation Equiv HasType Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## The operand order -/

/-- The operand order preserves typing. -/
theorem opLe_hasType {n : Nat} {a a' : LTm Σ' n} (h : OpLe a a') :
    ∀ {β : BoundCtx (Ty α) n} {A : Ty α}, HasType Σ' Γ₀ β a A → HasType Σ' Γ₀ β a' A := by
  induction h with
  | refl => exact id
  | label t hpq => intro β A h; cases h with | op ht => exact .op ht
  | op f _ ih => intro β A h; cases h with | op ha => exact .op (ih ha)
  | let₁ _ _ iha ihb => intro β A h; cases h with | let₁ ha hb => exact .let₁ (iha ha) (ihb hb)
  | pair _ _ iha ihb => intro β A h; cases h with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | let₂ _ _ iha ihc => intro β A h; cases h with | let₂ ha hc => exact .let₂ (iha ha) (ihc hc)
  | inl _ ih => intro β A h; cases h with | inl ha => exact .inl (ih ha)
  | inr _ ih => intro β A h; cases h with | inr ha => exact .inr (ih ha)
  | case _ _ _ ihe ihl ihr =>
    intro β A h; cases h with | case he hl hr => exact .case (ihe he) (ihl hl) (ihr hr)
  | abort _ ih => intro β A h; cases h with | abort ha => exact .abort (ih ha)
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-- **The operand order is compiled refinement**: each oriented step is an
instance of the primitive label law, in a LetCase context. -/
theorem opLe_refine {n : Nat} {a a' : LTm Σ' n} (h : OpLe a a') :
    ∀ {β : BoundCtx (Ty α) n} {A : Ty α}, HasType Σ' Γ₀ β a A →
      Refinement TEff.pure Γ₀ Q β a a' A := by
  induction h with
  | refl => exact fun h => Refinement.refl h
  | @label n k p q t hpq =>
    intro β A h
    exact Refinement.primitive (Or.inl ⟨k, p, q, t, hpq, rfl, rfl⟩) h (opLe_hasType (.label t hpq) h)
  | op f _ ih => intro β A h; cases h with | op ha => exact .op (ih ha)
  | let₁ _ _ iha ihb => intro β A h; cases h with | let₁ ha hb => exact .let₁ (iha ha) (ihb hb)
  | pair _ _ iha ihb => intro β A h; cases h with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | let₂ _ _ iha ihc => intro β A h; cases h with | let₂ ha hc => exact .let₂ (iha ha) (ihc hc)
  | inl _ ih => intro β A h; cases h with | inl ha => exact .inl (ih ha)
  | inr _ ih => intro β A h; cases h with | inr ha => exact .inr (ih ha)
  | case _ _ _ ihe ihl ihr =>
    intro β A h; cases h with | case he hl hr => exact .case (ihe he) (ihl hl) (ihr hr)
  | abort _ ih => intro β A h; cases h with | abort ha => exact .abort (ih ha)
  | trans h₁ _ ih₁ ih₂ => exact fun h => (ih₁ h).trans (ih₂ (opLe_hasType h₁ h))

/-! ## Soundness of native ordered replay -/

/-- The native equational replay of the guarded embeddings gives native ordered
validity of the endpoints: both sides have the same native arrow in every
model (`ReplayEqv.sound`, after `denoteRegion_bindBranchArguments`). -/
theorem replay_orderedRegionValidity {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : Positional.Capture.ReplayEqv TEff.pure β.toList (c.guardedSSA 0) (d.guardedSSA 0) [A]) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) c.endpoint.typed
      d.endpoint.typed := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
  let _ := ord
  have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
  have hu := (inferInstance : FreydCategory.CentralUnit J).unit_central
  have hc := c.toSSA_hasType (L := [A]) (exit := 0) rfl
  have hd := d.toSSA_hasType (L := [A]) (exit := 0) rfl
  have e1 := Region.denoteRegion_bindBranchArguments J M hu hc
  have e2 := Region.denoteRegion_bindBranchArguments J M hu hd
  have e3 := Positional.Capture.ReplayEqv.sound J M shared h hc.bindBranchArguments.hasType
    hd.bindBranchArguments.hasType
  exact le_of_eq (e1.trans (e3.trans e2.symm))

/-- **Native ordered replay is compiled refinement.** -/
theorem codeLe_refine {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) : Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A := by
  induction h with
  | refl c => exact Refinement.refl c.toLetCase.2.toHasType
  | @replay n β A c d h =>
    exact (Code.endpoint_orderedRegionValidity_iff_refine c d).mp (replay_orderedRegionValidity h)
  | @br n β A a a' h => exact opLe_refine h a.2.toHasType
  | @let₁ n β X A a a' b b' ha _ ih => exact Refinement.let₁ (opLe_refine ha a.2.toHasType) ih
  | @let₂ n β X Y A a a' b b' ha _ ih => exact Refinement.let₂ (opLe_refine ha a.2.toHasType) ih
  | @case n β X Y A e e' l l' r r' he _ _ ihl ihr =>
    exact Refinement.case (opLe_refine he e.2.toHasType) ihl ihr
  | join _ _ ihe ihb => exact Refinement.let₁ ihe ihb
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Replay of LetCase refinement constructors -/

variable {n : Nat} {β : BoundCtx (Ty α) n}

/-- **The primitive label law replays** as one native operand step. -/
theorem codeLe_of_label {k : K} {p q : P k} (hpq : p ≤ q) {t : LTm Σ' n} {A : Ty α}
    (d₁ : Derivation Σ' Γ₀ β (.op (TSig.eprim k p) t) A) (d₂ : Derivation Σ' Γ₀ β (.op (TSig.eprim k q) t) A) :
    CodeLe (Code.ofLetCase d₁) (Code.ofLetCase d₂) := by
  cases d₁
  cases d₂
  exact CodeLe.br (OpLe.label t hpq)

/-- **Equations replay natively** under the native pure let-β obligation. -/
theorem codeLe_of_equiv (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {a b : LTm Σ' n} {A : Ty α} (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A)
    (h : Equiv TEff.pure Γ₀ β a b A) : CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  CodeLe.replay (Positional.Capture.reify_equiv_of_pureLetBeta beta da db h)

/-- A bound computation's refinement replays through equations to `let`, under
the native pure let-β obligation. -/
theorem codeLe_of_bind (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {t t' a a' : LTm Σ' n} {Kt : LTm Σ' (n + 1)} {X A : Ty α}
    (dt : Derivation Σ' Γ₀ β t A) (dt' : Derivation Σ' Γ₀ β t' A)
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (dK : Derivation Σ' Γ₀ (β.snoc X) Kt A)
    (ht : Equiv TEff.pure Γ₀ β t (.let₁ a Kt) A) (ht' : Equiv TEff.pure Γ₀ β t' (.let₁ a' Kt) A)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase dt) (Code.ofLetCase dt') :=
  (codeLe_of_equiv beta dt (.let₁ da dK) ht).trans
    ((CodeLe.join h (.refl _)).trans (codeLe_of_equiv beta (.let₁ da' dK) dt' ht'.symm))

omit [∀ k, Preorder (P k)] in
/-- An operation's operand: `f(a) = let x = a in f(x)`. -/
theorem op_bind_equiv (f : Σ') {a : LTm Σ' n} (ha : HasType Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) :
    Equiv TEff.pure Γ₀ β (.op f a) (.let₁ a (.op f (.bv 0))) (instrTrg (τ := Ty α) f) := by
  have hb : HasType Σ' Γ₀ (β.snoc (instrTrg (τ := Ty α) f)) (.bv 0) (instrTrg (τ := Ty α) f) := .bv
  have hop : HasType Σ' Γ₀ (β.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0))
      (instrTrg (τ := Ty α) f) := .op .bv
  have e1 := Equiv.letEta (pureEff := TEff.pure) (HasType.op (f := f) ha)
  have e2 := Equiv.bindOp (pureEff := TEff.pure) (f := f) ha hb
  have e3 := Equiv.let₁ (.refl ha) (Equiv.letEta (pureEff := TEff.pure) hop)
  exact e1.symm.trans (e2.trans e3)

omit [∀ k, Preorder (P k)] in
/-- An injection's payload: `inl a = let x = a in inl x`. -/
theorem inl_bind_equiv {a : LTm Σ' n} {X Y : Ty α} (ha : HasType Σ' Γ₀ β a X) :
    Equiv TEff.pure Γ₀ β (.inl a) (.let₁ a (.inl (.bv 0))) (.coprod X Y) := by
  have hl : HasType Σ' Γ₀ (β.snoc X) (.inl (.bv 0)) (.coprod X Y) := .inl .bv
  have hr : HasType Σ' Γ₀ (β.snoc Y) (.inr (.bv 0)) (.coprod X Y) := .inr .bv
  exact ((Equiv.caseBetaL (pureEff := TEff.pure) ha hl hr).symm.trans
    (Equiv.caseEta (pureEff := TEff.pure) (.inl (B := Y) ha))).symm

omit [∀ k, Preorder (P k)] in
theorem inr_bind_equiv {b : LTm Σ' n} {X Y : Ty α} (hb : HasType Σ' Γ₀ β b Y) :
    Equiv TEff.pure Γ₀ β (.inr b) (.let₁ b (.inr (.bv 0))) (.coprod X Y) := by
  have hl : HasType Σ' Γ₀ (β.snoc X) (.inl (.bv 0)) (.coprod X Y) := .inl .bv
  have hr : HasType Σ' Γ₀ (β.snoc Y) (.inr (.bv 0)) (.coprod X Y) := .inr .bv
  exact ((Equiv.caseBetaR (pureEff := TEff.pure) hb hl hr).symm.trans
    (Equiv.caseEta (pureEff := TEff.pure) (.inr (A := X) hb))).symm

/-! ## Constructor replays -/

/-- `let` replays as a native `join` congruence. -/
theorem codeLe_of_let₁ {a a' : LTm Σ' n} {b b' : LTm Σ' (n + 1)} {X A : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (db : Derivation Σ' Γ₀ (β.snoc X) b A) (db' : Derivation Σ' Γ₀ (β.snoc X) b' A)
    (ha : CodeLe (Code.ofLetCase da) (Code.ofLetCase da'))
    (hb : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.let₁ da db)) (Code.ofLetCase (.let₁ da' db')) :=
  CodeLe.join ha hb

/-- `case` branches replay as a native `case` congruence. -/
theorem codeLe_of_case_branches {e : LTm Σ' n} {l l' r r' : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dl' : Derivation Σ' Γ₀ (β.snoc X) l' A)
    (dr : Derivation Σ' Γ₀ (β.snoc Y) r A) (dr' : Derivation Σ' Γ₀ (β.snoc Y) r' A)
    (hl : CodeLe (Code.ofLetCase dl) (Code.ofLetCase dl'))
    (hr : CodeLe (Code.ofLetCase dr) (Code.ofLetCase dr')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de dl' dr')) :=
  CodeLe.case (OpLe.refl e) hl hr

/-- A `let₂` body replays as a native `let₂` congruence. -/
theorem codeLe_of_let₂_body {e : LTm Σ' n} {c c' : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A) (dc' : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c' A)
    (hc : CodeLe (Code.ofLetCase dc) (Code.ofLetCase dc')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de dc')) :=
  CodeLe.let₂ (OpLe.refl e) hc

/-- An operation's operand replays, under the native pure let-β obligation. -/
theorem codeLe_of_op (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    (f : Σ') {a a' : LTm Σ' n}
    (da : Derivation Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) (da' : Derivation Σ' Γ₀ β a' (instrSrc (τ := Ty α) f))
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.op (f := f) da)) (Code.ofLetCase (.op (f := f) da')) :=
  codeLe_of_bind beta (.op da) (.op da') da da' (.op (f := f) .bv) (op_bind_equiv f da.toHasType)
    (op_bind_equiv f da'.toHasType) h

/-- A left injection's payload replays, under the native pure let-β obligation. -/
theorem codeLe_of_inl (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {a a' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.inl (B := Y) da)) (Code.ofLetCase (.inl (B := Y) da')) :=
  codeLe_of_bind beta (.inl da) (.inl da') da da' (.inl .bv) (inl_bind_equiv da.toHasType)
    (inl_bind_equiv da'.toHasType) h

/-- A right injection's payload replays, under the native pure let-β obligation. -/
theorem codeLe_of_inr (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {b b' : LTm Σ' n} {X Y : Ty α}
    (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.inr (A := X) db)) (Code.ofLetCase (.inr (A := X) db')) :=
  codeLe_of_bind beta (.inr db) (.inr db') db db' (.inr .bv) (inr_bind_equiv db.toHasType)
    (inr_bind_equiv db'.toHasType) h

/-- A `case` scrutinee replays, under the native pure let-β obligation. -/
theorem codeLe_of_case_scrutinee (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {e e' : LTm Σ' n} {l r : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y)) (de' : Derivation Σ' Γ₀ β e' (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dr : Derivation Σ' Γ₀ (β.snoc Y) r A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de' dl dr)) := by
  have hv : HasType Σ' Γ₀ (β.snoc (.coprod X Y)) (.bv 0) (.coprod X Y) := .bv
  obtain ⟨dK⟩ := Derivation.ofHasType (HasType.case hv dl.toHasType.underBinder dr.toHasType.underBinder)
  exact codeLe_of_bind beta (.case de dl dr) (.case de' dl dr) de de' dK
    (Equiv.bindCase de.toHasType dl.toHasType dr.toHasType)
    (Equiv.bindCase de'.toHasType dl.toHasType dr.toHasType) h

/-- A `let₂` scrutinee replays, under the native pure let-β obligation. -/
theorem codeLe_of_let₂_scrutinee (beta : Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure)
    {e e' : LTm Σ' n} {c : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y)) (de' : Derivation Σ' Γ₀ β e' (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de' dc)) := by
  have hv : HasType Σ' Γ₀ (β.snoc (.product X Y)) (.bv 0) (.product X Y) := .bv
  obtain ⟨dK⟩ := Derivation.ofHasType (HasType.let₂ hv dc.toHasType.underTwoBinders)
  exact codeLe_of_bind beta (.let₂ de dc) (.let₂ de' dc) de de' dK
    (Equiv.bindPair de.toHasType dc.toHasType) (Equiv.bindPair de'.toHasType dc.toHasType) h

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
