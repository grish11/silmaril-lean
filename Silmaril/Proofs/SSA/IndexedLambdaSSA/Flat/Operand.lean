module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Operand.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms

/-! # Erasure of positional flat operands -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedProducts Silmaril.Isotope
open LetCase.LocallyNameless (Tm)
open Morphism.CaseSSA (erase)

universe u v
variable {Φ : Type u} {Ψ : Type v} {n k : Nat} {p : Profile}

private theorem erase_tag (i : Fin k) (a : Tm Empty Φ n) :
    erase (tag .inl .inr i a) = tag .inl .inr i (erase a) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases rfl (fun j => congrArg LambdaSSA.Tm.inr (ih j)) i

private theorem erase_project (i : Fin k) (a : Tm Empty Φ n) :
    erase (Operand.project i a) = Expr.project i (erase a) := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases rfl (fun j => ih j (.let₂ a (.bv 0))) i

private theorem erase_skip (a : Tm Empty Φ (n + 1)) :
    erase a.underBinder = (erase a).rename (DeBruijn.lift Nat.succ) :=
  Morphism.CaseSSA.erase_rename _ _ (Morphism.CaseSSA.up_ren_related (fun _ => rfl)) a

private theorem erase_dispatch (a : Tm Empty Φ n) (b : Fin k → Tm Empty Φ (n + 1)) :
    erase (Operand.dispatch a b) = Expr.dispatch (erase a) (fun i => erase (b i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => simp only [Operand.dispatch, Expr.dispatch, erase, ih, erase_skip, Fin.val_zero]

theorem erase_expand (a : Operand p Φ n) : erase a.expand = a.erase.expand := by
  induction a <;>
    simp only [Operand.expand, Operand.erase, Expr.expand, erase, erase_tag, erase_project,
      erase_dispatch, *]
  case tuple =>
    rw [fold_map erase .unit .pair LambdaSSA.Tm.pair (fun _ _ => rfl)]
    simp only [Function.comp_def, erase, *]

private theorem cases_two {X Y : Type*} (f : X → Y) (a b : X) :
    (fun i : Fin 2 => f (Fin.cases a (fun _ => b) i)) =
      Fin.cases (f a) (fun _ => f b) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem erase_quote (p : Profile) (a : Tm Empty Φ n) :
    (Operand.quote p a).erase = Expr.quote p (erase a) := by
  induction a with
  | fv x => exact x.elim
  | unit => exact congrArg (Expr.tuple p.nil) (Subsingleton.elim _ _)
  | abort a ih => exact congrArg₂ (Expr.matchSum p.nil) ih (Subsingleton.elim _ _)
  | _ => simp only [Operand.quote, Operand.erase, Expr.quote, erase, cases_two, *]

theorem erase_mapInstr (f : Φ → Ψ) (a : Operand p Φ n) :
    (a.mapInstr f).erase = a.erase.mapInstr f := by
  induction a <;> simp only [Operand.erase, Operand.mapInstr, Expr.mapInstr, *]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat
