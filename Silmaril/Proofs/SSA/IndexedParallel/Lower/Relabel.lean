module

public import Silmaril.SSA.IndexedParallel.Lower.Defs

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]
variable {t : Tier} [CaseTypes t τ] {P Q : InstrSig τ ε} {Γ : Ctx ν τ}
  {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

namespace Proofs

private theorem cast_op (g : Q.Instr) (a : Expr t Q Γ β A)
    (s : A = instrSrc g) (e : instrTrg g = B) :
    (⟨_, Derivation.castResult e (.op (f := g)
      (Derivation.castResult s a.typing))⟩ : Expr t Q Γ β B) =
      ((a.cast s).op g).cast e := by
  cases s
  cases e
  rfl

theorem map_op (σ : P ⟶ Q) (f : P.Instr) (a : Expr t P Γ β (instrSrc f)) :
    (a.op f).map σ = Expr.relabelOp σ f (a.map σ) :=
  cast_op (σ.instr f) (a.map σ) (σ.source f).symm (σ.target f)

variable {m : Nat} {δ : BoundCtx τ m}

theorem map_cast (σ : P ⟶ Q) (e : Expr t P Γ β A) (h : A = B) :
    (e.cast h).map σ = (e.map σ).cast h := by cases h; rfl

theorem rename_cast (r : BoundCtx.Renaming β δ) (e : Expr t P Γ β A) (h : A = B) :
    rename r (e.cast h) = (rename r e).cast h := by cases h; rfl

private theorem rename_op (r : BoundCtx.Renaming β δ) (f : P.Instr)
    (e : Expr t P Γ β (instrSrc f)) :
    rename r (e.op f) = (rename r e).op f := rfl

private theorem rename_relabel (σ : P ⟶ Q) (r : BoundCtx.Renaming β δ) (f : P.Instr)
    (e : Expr t Q Γ β (instrSrc f)) :
    rename r (Expr.relabelOp σ f e) = Expr.relabelOp σ f (rename r e) := by
  simp only [Expr.relabelOp, rename_cast, rename_op]

private theorem map_bv (σ : P ⟶ Q) (i : Fin n) (h : β.get i = A) :
    Expr.map σ ⟨.bv i, h ▸ .bv⟩ = (⟨.bv i, h ▸ .bv⟩ : Expr t Q Γ β A) := by cases h; rfl

private def iter {h : t.HasIter} (a : Expr t P Γ β A)
    (b : Expr t P Γ (.snoc β A) (CaseTypes.sum (Tier.iterHasCase h) B A)) : Expr t P Γ β B :=
  ⟨_, .iter (h := h) a.typing b.typing⟩

theorem map_rename (σ : P ⟶ Q) (r : BoundCtx.Renaming β δ) (e : Expr t P Γ β A) :
    (rename r e).map σ = rename r (e.map σ) := by
  rcases e with ⟨_, d⟩
  induction d generalizing m with
  | fv | unit => rfl
  | bv => exact map_bv σ _ (r.typed _)
  | @op _ _ _ f d ih =>
    change (rename r ((Expr.mk _ d).op f)).map σ = rename r (((Expr.mk _ d).op f).map σ)
    rw [rename_op, map_op, map_op, rename_relabel, ih]
  | pair _ _ ih ik => exact congrArg₂ Expr.pair (ih r) (ik r)
  | par _ _ ih ik => exact congrArg₂ Expr.par (ih r) (ik r)
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ (ih r) (ik (r.up _))
  | let₂ _ _ ih ik => exact congrArg₂ Expr.let₂ (ih r) (ik ((r.up _).up _))
  | inl _ ih => exact congrArg Expr.inl (ih r)
  | inr _ ih => exact congrArg Expr.inr (ih r)
  | abort _ ih => exact congrArg Expr.abort (ih r)
  | case _ _ _ ih ik il => exact congr (congrArg₂ Expr.case (ih r) (ik (r.up _))) (il (r.up _))
  | iter _ _ ih ik => exact congrArg₂ iter (ih r) (ik (r.up _))

theorem map_gather (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches t P Γ β X) :
    (gather X e).map σ = gather X (fun i => (e i).map σ) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k _ ih => exact congrArg (Expr.par ((e 0).map σ)) (ih _ _)

theorem map_unpack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B) :
    (unpack β X b).map σ = unpack β X (b.map σ) := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact map_rename σ _ b
  | one => rfl
  | more k _ ih =>
    let r := BoundCtx.Renaming.underTwoBinders β (result X) (X 0) (result (Fin.tail X))
    exact congrArg (Expr.let₂ ⟨_, .bv (i := 0)⟩)
      ((map_rename σ r _).trans (congrArg (rename r) (ih (Fin.tail X) b)))

theorem map_letPar (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches t P Γ β X)
    (b : Expr t P Γ (scope β X).2 B) :
    (letPar X e b).map σ = letPar X (fun i => (e i).map σ) (b.map σ) := by
  match k with
  | 0 | 1 => rfl
  | _+2 => exact congrArg₂ Expr.let₂ (map_gather σ X e) (map_unpack σ (Fin.tail X) b)

theorem map_serial (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches t P Γ β X) :
    (serial X e).map σ = serial X (fun i => (e i).map σ) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k _ ih => exact congrArg (Expr.pair ((e 0).map σ)) (ih _ _)

theorem map_letTuple (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr t P Γ β (result X))
    (b : Expr t P Γ (scope β X).2 B) :
    (letTuple X e b).map σ = letTuple X (e.map σ) (b.map σ) := by
  match k with
  | 0 => exact congrArg (Expr.let₁ (e.map σ)) (map_unpack σ X b)
  | 1 => rfl
  | _+2 => exact congrArg (Expr.let₂ (e.map σ)) (map_unpack σ (Fin.tail X) b)

theorem map_tag (h : t.HasCase) (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) (a : Expr t P Γ β (X i)) :
    (tag h X i a).map σ = tag h X i (a.map σ) := by
  induction k using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0
  | more k _ ih => cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Expr.inr (ih (Fin.tail X) j a)

theorem map_dispatch (h : t.HasCase) (σ : P ⟶ Q) (X : Fin k → τ) (e : Expr t P Γ β (choice h X)) (b : Arms t P Γ β X B) :
    (dispatch h X e b).map σ = dispatch h X (e.map σ) (fun i => (b i).map σ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 | 1 => rfl
    | _+2 =>
      let v : Expr t P Γ (.snoc β (choice h (Fin.tail X))) _ := ⟨_, .bv (i := 0)⟩
      have he : (fun j => (tailArms h X b j).map σ) = tailArms h X (fun i => (b i).map σ) :=
        funext fun j => map_rename σ _ (b j.succ)
      exact congrArg (Expr.case (h := h) (e.map σ) ((b 0).map σ))
        ((ih (Fin.tail X) v (tailArms h X b)).trans (congrArg (dispatch h (Fin.tail X) (v.map σ)) he))

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
