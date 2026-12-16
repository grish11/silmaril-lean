module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Defs

/-! # Native flat expansion and typing -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat

open Silmaril.SSA.IndexedLambdaSSA Silmaril.Isotope
open LetCase.LocallyNameless (Tm HasType)
open Silmaril.SSA.IndexedLambdaSSA.Flat

universe u v w
variable {Φ : Type u} {Ψ : Type v} {τ : Type w} {l m n k : Nat} {p : Profile}

theorem native_labels (r : LambdaSSA.Flat Φ l n) : 0 < l := by
  induction r with
  | br i _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  | let₁ _ _ ih | let₂ _ _ ih | case _ _ _ ih _ => exact ih

private theorem cases_one {X : Type u} (x y : X) :
    Fin.cases (motive := fun _ => X) x (fun _ => y) (1 : Fin 2) = y := rfl

theorem expand_quote (p : Profile) (target : Fin l) (r : LambdaSSA.Flat Φ l n) :
    (Flat.quote p r).expand target = r := by
  induction r <;> simp_all [Flat.expand, Flat.expandTo, Flat.quote, dispatch, cases_one]

private theorem rename_mapInstr (f : Φ → Ψ) (ρ : Fin n → Fin m) (r : LambdaSSA.Flat Φ l n) :
    (renameNative ρ r).mapInstr f = renameNative ρ (r.mapInstr f) := by
  induction r generalizing m <;> simp [renameNative, LambdaSSA.Flat.mapInstr, *]

private theorem dispatch_mapInstr (f : Φ → Ψ) (target : Fin l)
    (a : Tm Empty Φ n) (r : Fin k → LambdaSSA.Flat Φ l (n + 1)) :
    (dispatch target a r).mapInstr f = dispatch target (a.mapInstr f) (fun i => (r i).mapInstr f) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => simp only [dispatch, LambdaSSA.Flat.mapInstr, ih, Tm.mapInstr, rename_mapInstr]

theorem expandTo_mapInstr (f : Φ → Ψ) (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    (r.mapInstr f).expandTo ι target = (r.expandTo ι target).mapInstr f := by
  induction r <;>
    simp only [Flat.mapInstr, expandTo, LambdaSSA.Flat.mapInstr, dispatch_mapInstr, Operand.expand_mapInstr, *]

variable [TypeFormers τ] [HasTy Φ τ] {L : Fin l → τ} {β : BoundCtx τ n}

private theorem typed_rename {δ : BoundCtx τ m} {ρ : Fin n → Fin m} (hρ : β.Ren δ ρ)
    {r : LambdaSSA.Flat Φ l n} (h : r.HasType L β) : (renameNative ρ r).HasType L δ := by
  induction h generalizing m with
  | br ha => exact .br (ha.rename ⟨ρ, hρ⟩)
  | let₁ ha _ ih => exact .let₁ (ha.rename ⟨ρ, hρ⟩) (ih (hρ.up _))
  | let₂ ha _ ih => exact .let₂ (ha.rename ⟨ρ, hρ⟩) (ih ((hρ.up _).up _))
  | case ha _ _ hs ht => exact .case (ha.rename ⟨ρ, hρ⟩) (hs (hρ.up _)) (ht (hρ.up _))

private theorem typed_dispatch (target : Fin l) (A : Fin k → τ) {a : Tm Empty Φ n}
    {r : Fin k → LambdaSSA.Flat Φ l (n + 1)} (ha : HasType Φ .nil β a (sumTy A))
    (hr : ∀ i, (r i).HasType L (β.snoc (A i))) : (dispatch target a r).HasType L β := by
  induction k generalizing n with
  | zero => exact .br (.abort ha)
  | succ k ih =>
    match k with
    | 0 => exact .let₁ ha (hr 0)
    | 1 => exact .case ha (hr 0) (hr 1)
    | _ + 2 =>
      refine .case ha (hr 0) (ih (fun i => A i.succ) .bv ?_)
      exact fun j => typed_rename ((BoundCtx.Ren.succ β _).up _) (hr j.succ)

theorem typed_expandTo {J : Fin m → τ} {ι : Fin l → Fin m} (target : Fin m)
    (hι : ∀ i, L i = J (ι i)) {r : Flat p Φ l n} (h : r.Typed L β) :
    (r.expandTo ι target).HasType J β := by
  induction h with
  | br ha => exact .br (hι _ ▸ Operand.Typed.expand ha)
  | let₁ ha _ ih => exact .let₁ (Operand.Typed.expand ha) ih
  | split ha _ ih => exact .let₂ (Operand.Typed.expand ha) ih
  | switch A ha _ ih => exact typed_dispatch target A (Operand.Typed.expand ha) ih

private theorem both {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (fun i => i.elim0))

theorem typed_quote (p : Profile) {r : LambdaSSA.Flat Φ l n} (h : r.HasType L β) :
    (Flat.quote p r).Typed L β := by
  induction h with
  | br ha => exact .br (Operand.typed_quote p ha)
  | let₁ ha _ ih => exact .let₁ (Operand.typed_quote p ha) ih
  | let₂ ha _ ih => exact .split (Operand.typed_quote p ha) ih
  | @case _ _ _ _ _ A B ha _ _ hs ht =>
    let row : Fin 2 → τ := Fin.cases A (fun _ => B)
    exact .switch row (Operand.typed_quote p ha) (both hs ht)

theorem typed_mapInstr [HasTy Ψ τ] {f : Φ → Ψ} (hf : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {r : Flat p Φ l n} (h : r.Typed L β) : (r.mapInstr f).Typed L β := by
  induction h with
  | br ha => exact .br (Operand.Typed.mapInstr hf ha)
  | let₁ ha _ ih => exact .let₁ (Operand.Typed.mapInstr hf ha) ih
  | split ha _ ih => exact .split (Operand.Typed.mapInstr hf ha) ih
  | switch A ha _ ih => exact .switch A (Operand.Typed.mapInstr hf ha) ih

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat
