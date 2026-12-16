module

public import Silmaril.SSA.AllocationFreshness.Invariant.Defs
public import Silmaril.SSA.AllocationFreshness.Structural.Thms
public import Silmaril.SSA.AllocationFreshness.Action.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

variable {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {t u : RTm (model N) Γ l .reg}

private theorem empty : Bounded L t .bot := fun _ _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩

private theorem narrow (h : Bounded L t P) (hK : SubD K L) : Bounded K t P :=
  mono h (fun _ => Set.Subset.rfl) hK.sound.1

private theorem conseq (h : Bounded L t P) (hQ : Q.Entails P) : Bounded L t Q :=
  mono h hQ (fun _ _ => Set.Subset.rfl)

private theorem effect (h : Bounded L t P) (he : L.set Fx.none = K.set Fx.none) : Bounded K t P :=
  mono h (fun _ => Set.Subset.rfl) (fun γ a => (LTyR.at_eq_of_set_eq he γ a).subset)

private theorem plain {sg : Specs (model N)} (hs : sg.sp .alloc = allocSpec) {f : SEOp}
    {v v' : Tm sig .pure Γ (sig.esrc f)} (hv : (model N).ValEq v v') (e : Tm sig .pure Γ (sg.sp f).G)
    {r : RTm (model N) (sig.etrg f :: Γ) l .reg} {F : Assn (model N) Γ}
    (ht : TypReg L.wk r (((sg.sp f).postAt v e).star F.wk)) :
    Bounded L (.op f v' r) (((sg.sp f).preAt v e).star F) := by
  have pre : (sg.sp f).preAt v e = (sg.sp f).preAt v' e :=
    Assn.ext fun γ => congrArg (fun x => (sg.sp f).pre x ((model N).val e γ)) (hv γ)
  have post : (sg.sp f).postAt v e = (sg.sp f).postAt v' e :=
    Assn.ext fun γ => congrArg (fun x => (sg.sp f).post x ((model N).val e γ.1) γ.2) (hv γ.1)
  rw [pre]
  rw [post] at ht
  exact action hs v' e r F (fun γ w hw => ht γ w hw.1)

/-- The full derivation system preserves the bound. Signature-specific
entries are the only equations checked separately. -/
theorem Proofs.invariant {sg : Specs (model N)} {E : EffAlg (model N)}
    (hs : sg.sp .alloc = allocSpec) (hv : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (ha : ∀ {Γ : Ctx sig} {l : sig.LTy} (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l .reg)
      (P : Assn (model N) Γ), sg.ax L t u P → EqReg L t u P)
    (hb : BoundedEntries sg) {j : Judg (model N) E} (h : Der sg E j) : Invariant j := by
  have valid {i : Judg (model N) E} (d : Der sg E i) : i.Valid :=
    Der.sound equivariant noInvent Heap.w1 w2 hv ha d
  induction h with
  | op v e d _ => exact plain hs (fun _ => rfl) e (valid d).typ
  | opFresh v e _ d _ => exact action hs v e _ _ (valid d).typ
  | conseq _ h ih => exact conseq ih h
  | narrowReg _ h ih => exact narrow ih h
  | or _ _ ih ih' => exact union ih ih'
  | exReg _ ih => exact hide ih
  | bot => exact empty
  | frameReg _ F ih => exact frame ih F
  | subEffectReg _ _ ih => exact ih
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | thenReg _ δ ih =>
    exact mono ih (fun _ => Set.Subset.rfl) (fun γ a => by rw [LTyR.at_seq])
  | roInv d hr F' F δ _ => exact read_only (valid d) hr F' F (E.fx δ)
  | forgetReg _ ih => exact ih
  | reflReg _ ih => exact ⟨ih, ih⟩
  | symmReg _ ih => exact ⟨ih.2, ih.1⟩
  | transReg _ _ ih ih' => exact ⟨ih.1, ih'.2⟩
  | conseqEq _ h ih => exact ⟨conseq ih.1 h, conseq ih.2 h⟩
  | narrowEq _ h ih => exact ⟨narrow ih.1 h, narrow ih.2 h⟩
  | orEq _ _ ih ih' => exact ⟨union ih.1 ih'.1, union ih.2 ih'.2⟩
  | exEq _ ih => exact ⟨hide ih.1, hide ih.2⟩
  | botEq => exact ⟨empty, empty⟩
  | frameEq _ F ih => exact ⟨frame ih.1 F, frame ih.2 F⟩
  | effEq _ h ih => exact ⟨effect ih.1 h, effect ih.2 h⟩
  | congOp e he d _ =>
    exact ⟨plain hs (fun _ => rfl) e (valid d).1.typ, plain hs he e (valid d).2.1.typ⟩
  | ax σ F hax =>
    obtain ⟨hu, hw⟩ := hb _ _ _ _ hax σ
    exact ⟨frame hu F, frame hw F⟩
  | det _ _ _ _ _ ih ih' _ => exact ⟨ih, ih'⟩
  | app | let_ | letpair | case | abort | sletReg | inhale | exhale | observe | new
  | par | inhaleTotal | refillTotal | newInhaleTotal => intro v r eq; cases eq
  | congApp | congLet | congLetpair | congCase | congSletReg | congInhale | congExhale
  | congObserve | congNew | ghostAssnInhale | ghostAssnExhale | ghostAssnObserve =>
    constructor <;> intro v r eq <;> cases eq
  | arrBeta | letBeta | prodBeta | prodEta | sumBetaL | sumBetaR | sumEta | stoupBetaReg
  | zeroEta | rewrite | observeLaw | exhaleWeaken | exhaleInhale | newDiscard | inhaleInhale
  | exhaleExhale | newCommOp | newCommInhale | newCommExhale | newCommObserve | newCommNew
  | inhaleExhale | newInhaleExhale | newInhale | havocIdem | havocAbsorb | discard | duplicate
  | commuteRo | replace => rename_i ih ih'; exact ⟨ih, ih'⟩
  | _ => exact True.intro

/-- All original derivations, for any sequential effect algebra. -/
theorem Proofs.original {E : EffAlg (model N)} {j : Judg (model N) E}
    (h : Der (specs N) E j) : Invariant j := by
  exact Proofs.invariant rfl specs_valid (fun _ _ _ _ e => e.elim) (fun _ _ _ _ e => e.elim) h

end SSA.AllocationFreshness
