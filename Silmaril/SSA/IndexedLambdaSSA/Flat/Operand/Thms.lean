module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Operand.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Operand

/-! # Exact translation between indexed and native flat operands -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Operand

open Silmaril.Isotope
open LetCase.LocallyNameless (Tm HasType)
open Morphism

universe u v w
variable {Φ : Type u} {Ψ : Type v} {n : Nat} {p : Profile}

/-- The two expansions perform exactly the same primitive calls in the same order. -/
@[simp] theorem erase_expand (a : Operand p Φ n) : CaseSSA.erase a.expand = a.erase.expand :=
  Proofs.SSA.IndexedLambdaSSA.Flat.erase_expand a

@[simp] theorem erase_quote (p : Profile) (a : Tm Empty Φ n) :
    (quote p a).erase = Expr.quote p (CaseSSA.erase a) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.erase_quote p a

@[simp] theorem expand_quote (p : Profile) (a : Tm Empty Φ n) : (quote p a).expand = a :=
  CaseSSA.erase_injective (by rw [erase_expand, erase_quote, Expr.expand_quote])

@[simp] theorem erase_mapInstr (f : Φ → Ψ) (a : Operand p Φ n) :
    (a.mapInstr f).erase = a.erase.mapInstr f :=
  Proofs.SSA.IndexedLambdaSSA.Flat.erase_mapInstr f a

@[simp] theorem expand_mapInstr (f : Φ → Ψ) (a : Operand p Φ n) :
    (a.mapInstr f).expand = a.expand.mapInstr f :=
  CaseSSA.erase_injective (by simp only [erase_expand, erase_mapInstr, Expr.expand_mapInstr,
    CaseSSA.erase_mapInstr])

variable {τ : Type w} [TypeFormers τ] [HasTy Φ τ] {β : BoundCtx τ n} {A : τ}

theorem Typed.expand {a : Operand p Φ n} (h : Typed β a A) :
    HasType Φ .nil β a.expand A :=
  CaseSSA.hasType_of_erase (by rw [erase_expand]; exact Expr.Typed.expand h)

theorem typed_quote (p : Profile) {a : Tm Empty Φ n} (h : HasType Φ .nil β a A) :
    Typed β (quote p a) A := by
  rw [Typed, erase_quote]
  exact Expr.typed_quote p (CaseSSA.erase_hasType h)

theorem Typed.mapInstr [HasTy Ψ τ] {f : Φ → Ψ}
    (hf : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {a : Operand p Φ n} (h : Typed β a A) : Typed β (a.mapInstr f) A := by
  rw [Typed, erase_mapInstr]
  exact Expr.Typed.mapInstr hf h

end Silmaril.SSA.IndexedLambdaSSA.Operand
