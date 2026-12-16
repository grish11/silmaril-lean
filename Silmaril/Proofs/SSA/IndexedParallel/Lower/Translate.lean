module

public import Silmaril.SSA.IndexedParallel.Lower.Syntax
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Relabel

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
variable {p : Profile}

theorem expand_quote (ht : t ≠ .iter) (p : Profile) (a : Expr t P Γ β A) : (Term.quote ht p a).expand = a := by
  rcases a with ⟨_, d⟩
  induction d with
  | fv | bv | unit => rfl
  | op _ ih => exact congrArg (Expr.op _) ih
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ ih ik
  | pair _ _ ih ik => exact congrArg₂ Expr.pair ih ik
  | let₂ _ _ ih ik => exact congrArg₂ Expr.let₂ ih ik
  | inl _ ih => exact congrArg Expr.inl ih
  | inr _ ih => exact congrArg Expr.inr ih
  | case _ _ _ ih ik il => exact congr (congrArg₂ Expr.case ih ik) il
  | abort _ ih => exact congrArg Expr.abort ih
  | iter => exact (ht ‹t.HasIter›).elim
  | par _ _ ih ik => exact congrArg₂ Expr.par ih ik

private theorem expand_cast (a : Term t p P Γ β A) (h : A = B) :
    (a.cast h).expand = a.expand.cast h := by cases h; rfl

private theorem expand_relabel (σ : P ⟶ Q) (f : P.Instr) (a : Term t p Q Γ β (instrSrc f)) :
    (Term.relabelOp σ f a).expand = Expr.relabelOp σ f a.expand := by
  simp only [Term.relabelOp, expand_cast, Term.expand, Expr.relabelOp]

theorem expand_map (σ : P ⟶ Q) (a : Term t p P Γ β A) :
    (a.map σ).expand = a.expand.map σ := by
  induction a with
  | fv | bv => rfl
  | op f a ih =>
    exact ((expand_relabel σ f _).trans (congrArg (Expr.relabelOp σ f) ih)).trans (map_op σ f _).symm
  | let₁ _ _ ih ik => exact congrArg₂ Expr.let₁ ih ik
  | tuple _ X _ ih => exact (congrArg (serial X) (funext ih)).trans (map_serial σ X _).symm
  | letTuple _ X _ _ ih ik => exact (congrArg₂ (letTuple X) ih ik).trans (map_letTuple σ X _ _).symm
  | tag h _ X i _ ih => exact (congrArg (tag h X i) ih).trans (map_tag h σ X i _).symm
  | switch h _ X _ _ ih ik =>
    exact (congrArg₂ (dispatch h X) ih (funext ik)).trans (map_dispatch h σ X _ _).symm
  | par _ X _ ih => exact (congrArg (gather X) (funext ih)).trans (map_gather σ X _).symm
  | bindPar _ X _ _ ih ik =>
    exact (congrArg₂ (letPar X) (funext ih) ik).trans (map_letPar σ X _ _).symm

private theorem quote_cast (ht : t ≠ .iter) (p : Profile) (a : Expr t P Γ β A) (h : A = B) :
    Term.quote ht p (a.cast h) = (Term.quote ht p a).cast h := by cases h; rfl

private theorem quote_op (ht : t ≠ .iter) (p : Profile) (f : P.Instr) (a : Expr t P Γ β (instrSrc f)) :
    Term.quote ht p (a.op f) = .op f (Term.quote ht p a) := rfl

private theorem quote_relabel (ht : t ≠ .iter) (p : Profile) (σ : P ⟶ Q) (f : P.Instr)
    (a : Expr t Q Γ β (instrSrc f)) :
    Term.quote ht p (Expr.relabelOp σ f a) = Term.relabelOp σ f (Term.quote ht p a) := by
  simp only [Expr.relabelOp, quote_cast, quote_op, Term.relabelOp]

private theorem map_par₂ (σ : P ⟶ Q) (a : Term t p P Γ β A) (b : Term t p P Γ β B) :
    (a.par₂ b).map σ = (a.map σ).par₂ (b.map σ) := by
  apply congrArg (Term.par p.pair (Fin.cons A (fun _ => B)))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_unit (σ : P ⟶ Q) :
    (Term.unit : Term t p P Γ β unit).map σ = Term.unit := by
  apply congrArg (Term.tuple p.nil Fin.elim0)
  funext i
  exact i.elim0

private theorem map_pair (σ : P ⟶ Q) (a : Term t p P Γ β A) (b : Term t p P Γ β B) :
    (a.pair b).map σ = (a.map σ).pair (b.map σ) := by
  apply congrArg (Term.tuple p.pair (Fin.cons A (fun _ => B)))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_case {h : t.HasCase} (σ : P ⟶ Q) (a : Term t p P Γ β (CaseTypes.sum h A B))
    (l : Term t p P Γ (.snoc β A) C) (r : Term t p P Γ (.snoc β B) C) :
    (a.case l r).map σ = (a.map σ).case (l.map σ) (r.map σ) := by
  apply congrArg (Term.switch h p.pair (Fin.cons A (fun _ => B)) (a.map σ))
  funext i
  cases i using Fin.cases <;> rfl

private theorem map_abort {h : t.HasCase} (σ : P ⟶ Q) (a : Term t p P Γ β (CaseTypes.zero h)) :
    (a.abort (A := A)).map σ = (a.map σ).abort := by
  apply congrArg (Term.switch h p.nil Fin.elim0 (a.map σ))
  funext i
  exact i.elim0

theorem quote_map (ht : t ≠ .iter) (p : Profile) (σ : P ⟶ Q) (a : Expr t P Γ β A) :
    Term.quote ht p (a.map σ) = (Term.quote ht p a).map σ := by
  rcases a with ⟨_, d⟩
  induction d with
  | fv | bv => rfl
  | unit => exact (map_unit σ).symm
  | @op _ _ _ f d ih =>
    change Term.quote ht p (((Expr.mk _ d).op f).map σ) = _
    rw [map_op, quote_relabel, ih]
    rfl
  | let₁ _ _ ih ik => exact congrArg₂ Term.let₁ ih ik
  | pair _ _ ih ik => exact (congrArg₂ Term.pair ih ik).trans (map_pair σ _ _).symm
  | let₂ _ _ ih ik => exact congrArg₂ Term.let₂ ih ik
  | inl _ ih => exact congrArg Term.inl ih
  | inr _ ih => exact congrArg Term.inr ih
  | case _ _ _ ih ik il =>
    exact (congr (congrArg₂ Term.case ih ik) il).trans (map_case σ _ _ _).symm
  | abort _ ih => exact (congrArg Term.abort ih).trans (map_abort σ _).symm
  | iter => exact (ht ‹t.HasIter›).elim
  | par _ _ ih ik => exact (congrArg₂ Term.par₂ ih ik).trans (map_par₂ σ _ _).symm

theorem indexed_not_injective (t : Tier) [CaseTypes t τ] (P : InstrSig τ ε) (Γ : Ctx ν τ) (β : BoundCtx τ n) :
    ¬ Function.Injective (Term.expand : Term t .indexed P Γ β unit → Expr t P Γ β unit) := by
  intro h
  let e : Term t .indexed P Γ β unit := .unit
  let f : Term t .indexed P Γ β unit := .par (.indexed (.inl rfl)) (fun _ : Fin 1 => unit) (fun _ => e)
  have eq : f = e := h rfl
  dsimp only [e, f] at eq
  contradiction

private theorem map_term_cast (σ : P ⟶ Q) (h : A = B) (a : Term t p P Γ β A) :
    (a.cast h).map σ = (a.map σ).cast h := by cases h; rfl

private theorem cast_cast (h : A = B) (k : B = C) (a : Term t p P Γ β A) :
    (a.cast h).cast k = a.cast (h.trans k) := by cases h; cases k; rfl

private theorem map_term_op (σ : P ⟶ Q) (f : P.Instr) (a : Term t p P Γ β (instrSrc f)) :
    (Term.op f a).map σ = Term.relabelOp σ f (a.map σ) := rfl

private theorem map_relabel {R : InstrSig τ ε} (σ : P ⟶ Q) (θ : Q ⟶ R) (f : P.Instr)
    (a : Term t p Q Γ β (instrSrc f)) :
    (Term.relabelOp σ f a).map θ = Term.relabelOp (σ ≫ θ) f (a.map θ) := by
  simp only [Term.relabelOp, map_term_cast, map_term_op, cast_cast]
  rfl

theorem term_map_id (a : Term t p P Γ β A) : a.map (𝟙 P) = a := by
  induction a with
  | fv | bv => rfl
  | op f _ ih => exact congrArg (Term.op f) ih
  | let₁ _ _ ih ik => exact congrArg₂ Term.let₁ ih ik
  | tuple s X _ ih => exact congrArg (Term.tuple s X) (funext ih)
  | letTuple s X _ _ ih ik => exact congrArg₂ (Term.letTuple s X) ih ik
  | tag h s X i _ ih => exact congrArg (Term.tag h s X i) ih
  | switch h s X _ _ ih ik => exact congrArg₂ (Term.switch h s X) ih (funext ik)
  | par s X _ ih => exact congrArg (Term.par s X) (funext ih)
  | bindPar s X _ _ ih ik => exact congrArg₂ (Term.bindPar s X) (funext ih) ik

theorem term_map_comp {R : InstrSig τ ε} (σ : P ⟶ Q) (θ : Q ⟶ R) (a : Term t p P Γ β A) :
    (a.map σ).map θ = a.map (σ ≫ θ) := by
  induction a with
  | fv | bv => rfl
  | op f a ih => exact (map_relabel σ θ f (a.map σ)).trans (congrArg (Term.relabelOp (σ ≫ θ) f) ih)
  | let₁ _ _ ih ik => exact congrArg₂ Term.let₁ ih ik
  | tuple s X _ ih => exact congrArg (Term.tuple s X) (funext ih)
  | letTuple s X _ _ ih ik => exact congrArg₂ (Term.letTuple s X) ih ik
  | tag h s X i _ ih => exact congrArg (Term.tag h s X i) ih
  | switch h s X _ _ ih ik => exact congrArg₂ (Term.switch h s X) ih (funext ik)
  | par s X _ ih => exact congrArg (Term.par s X) (funext ih)
  | bindPar s X _ _ ih ik => exact congrArg₂ (Term.bindPar s X) (funext ih) ik

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
